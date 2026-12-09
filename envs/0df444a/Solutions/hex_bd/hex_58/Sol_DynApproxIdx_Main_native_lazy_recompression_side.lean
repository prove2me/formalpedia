-- Prove2me | solution 1 for DynApproxIdx.Main.native_lazy_recompression_side
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T22:03:51.721979+00:00
-- url     : https://prove2.me/submissions/c182a9ee-e442-4f7d-8189-8edba1d0e7d7

import Definitions.hex_33.hex_6c.Def_DynApproxIdx_Main_NativeLazyParseSide
open DynApproxIdx.Main NativeLazyParseSide DynBrooks RangeTree.RAM
private def Frame {w : ℕ} (S : Finset ℕ) (c u : Config w) :=
  u.input=c.input ∧ u.output=c.output ∧ (∀j,j∉S → u.mem j=c.mem j) ∧ u.written⊆c.written∪S
private theorem initial {w} (S : Finset ℕ) (c : Config w) : Frame S c c := ⟨rfl,rfl,fun _ _=>rfl,Finset.subset_union_left ..⟩
private theorem assignment {w S} {c u : Config w} (f : Frame S c u) (j : ℕ) (v : BitVec w) (hj : j∈S) :
    Frame S c (u.assign j v) := by
  refine ⟨f.1,f.2.1,?_,?_⟩
  · intro a ha;have ne : a≠j:=by rintro rfl;exact ha hj
    simpa [Config.assign,Function.update_of_ne ne] using f.2.2.1 a ha
  · intro a ha;change a∈insert j u.written at ha
    rcases Finset.mem_insert.mp ha with rfl|was
    · exact Finset.mem_union.mpr (Or.inr hj)
    · exact f.2.2.2 was
private theorem space {w S} {c u : Config w} (f : Frame S c u) :
    usedCells u≤usedCells c+S.card := by
  have incl : {j : ℕ | u.mem j≠0}⊆{j : ℕ | c.mem j≠0}∪(↑S : Set ℕ) := by
    intro j h
    by_cases hj : j∈S
    · exact Or.inr hj
    · exact Or.inl (by change c.mem j≠0;rw [←f.2.2.1 _ hj];exact h)
  exact (Set.encard_le_encard incl).trans (by simpa [usedCells] using Set.encard_union_le {j : ℕ | c.mem j≠0} (↑S : Set ℕ))
private theorem point {w S} {c u : Config w} {n} (f : Frame S c u) (lo : c.coinPos≤u.coinPos) (hi : u.coinPos≤c.coinPos+n) :
    u.input=c.input ∧ u.output=c.output ∧ c.coinPos≤u.coinPos ∧ u.coinPos≤c.coinPos+n ∧
    (∀j,j∉S → u.mem j=c.mem j) ∧ u.written⊆c.written∪S ∧ usedCells u≤usedCells c+S.card :=
  ⟨f.1,f.2.1,lo,hi,f.2.2.1,f.2.2.2,space f⟩
private theorem active {w pc} {P : Program} (hp : At P pc (code pc)) (u : Config w) (here : pc≤u.pc) (end' : u.pc<pc+12) :
    pc≤u.pc ∧ u.pc<pc+12 ∧ ¬ IsCompleted P u := by
  refine ⟨here,end',?_⟩
  rintro ⟨⟨r,atRead⟩,_⟩
  let k:=u.pc-pc
  have h : pc+k=u.pc:=by dsimp [k];omega
  have len : k<12:=by dsimp [k];omega
  have ins:=hp k len
  rw [h,atRead] at ins
  have noRead : (.read r : Instr)∉code pc:=by simp [code]
  exact noRead (List.mem_of_getElem? ins.symm)
private theorem advance {w} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (j : ℕ) :
    run P ω c (j+1)=step P ω (run P ω c j) := Function.iterate_succ_apply' ..
private theorem masked {w : ℕ} (z : BitVec w) : (z &&& (1#w))=word (low z) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  unfold low;cases z.getLsbD 0 <;> simp [word,BitVec.ofBool]
  exact BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide)
private theorem cacheUpdate {w sb fb N id} {old now : ℕ→BitVec w} {t : Cache} {val}
    (hi : id<N) (sbLo : 128 ≤ sb) (sbEnd : sb+N≤fb) (store : cached old sb fb N t)
    (test : now (fb+id)=1) (value : now (sb+id)=word val)
    (keep : ∀j,128≤j → j≠sb+id → j≠fb+id → now j=old j) :
    cached now sb fb N (Function.update t id (some val)) := by
  intro j hj
  by_cases same : j=id
  · subst j;rw [Function.update_self];exact ⟨test,value⟩
  · rw [Function.update_of_ne same]
    have a:=keep (sb+j) (by omega) (by omega) (by omega)
    have b:=keep (fb+j) (by omega) (by omega) (by omega)
    have prev:=store j hj
    cases g : t j <;> rw [g] at prev <;> simpa only [cell,a,b] using prev

set_option maxHeartbeats 2000000 in
private theorem hitRun {w pc sb fb N id : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (b : Bool)
    (_hw : 0<w) (sl : 128 ≤ sb) (sep : sb+N≤fb) (cap : fb+N≤2^w) (iok : id<N) (hp : At P pc (code pc))
    (cp : c.pc=pc) (r46 : (c.mem 46).toNat=sb) (r47 : (c.mem 47).toNat=fb) (r55 : (c.mem 55).toNat=id)
    (flag : c.mem (fb+id)=1) (bit : c.mem (sb+id)=word b) :
    let S : Finset ℕ:=scratch
    let out:=run P ω c 8
    out.pc=pc+12 ∧ out.mem 56=word (b) ∧ out.coinPos=c.coinPos+0 ∧ out.mem (fb+id)=1 ∧ out.mem (sb+id)=word (b) ∧
      (∀ j ≤ 8,let u:=run P ω c j
        u.input=c.input ∧ u.output=c.output ∧ c.coinPos≤u.coinPos ∧ u.coinPos≤c.coinPos+0 ∧
        (∀a,a∉S → u.mem a=c.mem a) ∧ u.written⊆c.written∪S ∧ usedCells u≤usedCells c+S.card) ∧
      ∀ j<8,let u:=run P ω c j
        pc≤u.pc ∧ u.pc<pc+12 ∧ ¬ IsCompleted P u := by
  intro S out
  have p14 : ((c.mem 46)+(c.mem 55)).toNat=sb+id:=by rw [BitVec.toNat_add,r46,r55,Nat.mod_eq_of_lt (by omega)]
  have p15 : ((c.mem 47)+(c.mem 55)).toNat=fb+id:=by rw [BitVec.toNat_add,r47,r55,Nat.mod_eq_of_lt (by omega)]
  have atI (j : ℕ) (h : j<12) := hp j h
  have not56 (q : ℕ) (H : 56<q) : q≠14 ∧ q≠15 ∧ q≠16 ∧ q≠17 ∧ q≠56 :=by omega
  rcases not56 (sb+id) (by omega) with ⟨ds14,ds15,ds16,ds17,ds56⟩
  rcases not56 (fb+id) (by omega) with ⟨dg14,dg15,dg16,dg17,dg56⟩
  have planes : sb≠fb :=by omega
  have dis : sb+id≠fb+id :=by omega
  have f0 : Frame S c c:=initial S c
  have run0 : run P ω c 0=c:=rfl
  have pc0 : c.pc=pc+0:=cp
  let a1:=c.assign 14 (c.mem 46+c.mem 55)
  have ins1 : P[pc+0]?=some (.add 14 46 55):=atI 0 (by decide)
  have run1 : run P ω c 1=a1 := by
    rw [advance P ω c 0,run0]
    simp only [step,pc0,ins1]
    simp [a1,Config.assign,cp]
  have pc1 : a1.pc=pc+1:=by simp [a1,Config.assign,cp ]
  have f1 : Frame S c a1:=assignment f0 14 _ (by simp [S,scratch])
  let a2:=a1.assign 15 (c.mem 47+c.mem 55)
  have ins2 : P[pc+1]?=some (.add 15 47 55):=atI 1 (by decide)
  have run2 : run P ω c 2=a2 := by
    rw [advance P ω c 1,run1]
    simp only [step,pc1,ins2]
    simp [a2,a1,Config.assign,cp,Function.update_of_ne]
  have pc2 : a2.pc=pc+2:=by simp [a2,a1,Config.assign,cp ]
  have f2 : Frame S c a2:=assignment f1 15 _ (by simp [S,scratch])
  let a3:=a2.assign 16 1
  have ins3 : P[pc+2]?=some (.one 16):=atI 2 (by decide)
  have run3 : run P ω c 3=a3 := by
    rw [advance P ω c 2,run2]
    simp only [step,pc2,ins3]
    simp [a3,a2,a1,Config.assign,cp]
  have pc3 : a3.pc=pc+3:=by simp [a3,a2,a1,Config.assign,cp ]
  have f3 : Frame S c a3:=assignment f2 16 _ (by simp [S,scratch])
  let a4:=a3.assign 17 1
  have ins4 : P[pc+3]?=some (.load 17 15):=atI 3 (by decide)
  have run4 : run P ω c 4=a4 := by
    rw [advance P ω c 3,run3]
    simp only [step,pc3,ins4]
    simp [a4,a3,a2,a1,Config.assign,cp,p15,flag,Function.update_of_ne,dg14,dg15,dg16]
  have pc4 : a4.pc=pc+4:=by simp [a4,a3,a2,a1,Config.assign,cp ]
  have f4 : Frame S c a4:=assignment f3 17 _ (by simp [S,scratch])
  let a5:=a4.assign 17 0
  have ins5 : P[pc+4]?=some (.sub 17 17 16):=atI 4 (by decide)
  have run5 : run P ω c 5=a5 := by
    rw [advance P ω c 4,run4]
    simp only [step,pc4,ins5]
    simp [a5,a4,a3,a2,a1,Config.assign,cp,Function.update_of_ne]
  have pc5 : a5.pc=pc+5:=by simp [a5,a4,a3,a2,a1,Config.assign,cp ]
  have f5 : Frame S c a5:=assignment f4 17 _ (by simp [S,scratch])
  let a6:={a5 with pc:=pc+6}
  have ins6 : P[pc+5]?=some (.bltz 17 (pc+8)):=atI 5 (by decide)
  have run6 : run P ω c 6=a6 := by
    rw [advance P ω c 5,run5]
    simp only [step,pc5,ins6]
    simp [a6,a5,a4,a3,a2,a1,Config.assign,cp]
  have pc6 : a6.pc=pc+6:=by simp [a6]
  have f6 : Frame S c a6:=f5
  let a7:=a6.assign 56 (word b)
  have ins7 : P[pc+6]?=some (.load 56 14):=atI 6 (by decide)
  have run7 : run P ω c 7=a7 := by
    rw [advance P ω c 6,run6]
    simp only [step,pc6,ins7]
    simp [a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,p14,bit,Function.update_of_ne,ds14,ds15,ds16,ds17]
  have pc7 : a7.pc=pc+7:=by simp [a7,a6,a5,a4,a3,a2,a1,Config.assign,cp ]
  have f7 : Frame S c a7:=assignment f6 56 _ (by simp [S,scratch])
  let a8:={a7 with pc:=pc+12}
  have ins8 : P[pc+7]?=some (.jmp (pc+12)):=atI 7 (by decide)
  have run8 : run P ω c 8=a8 := by
    rw [advance P ω c 7,run7]
    simp only [step,pc7,ins8]
    simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp]
  have pc8 : a8.pc=pc+12:=by simp [a8]
  have f8 : Frame S c a8:=f7
  have sideHigh : 56<sb+id:=by omega
  have flagHigh : 56<fb+id:=by omega
  have neq : sb+id≠fb+id:=by omega
  have clean (j : ℕ) (h : 56<j) : j≠14 ∧ j≠15 ∧ j≠16 ∧ j≠17 ∧ j≠56 :=by omega
  rcases clean _ sideHigh with ⟨s14,s15,s16,s17,s56⟩
  rcases clean _ flagHigh with ⟨g14,g15,g16,g17,g56⟩
  have val : a8.mem 56=word (b):=by simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp]
  have finalFlag : a8.mem (fb+id)=1:=by simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,flag,Function.update_of_ne,g14,g15,g16,g17,g56]
  have finalSide : a8.mem (sb+id)=word (b):=by simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,bit,Function.update_of_ne,s14,s15,s16,s17,s56]
  have coin : a8.coinPos=c.coinPos+0:=by simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign]
  have fin : out=a8:=run8
  refine ⟨fin ▸ pc8,fin ▸ val,fin ▸ coin,fin ▸ finalFlag,fin ▸ finalSide,?_,?_⟩
  · intro j hj;interval_cases j
    · rw [run0];exact point f0 (by simp) (by simp)
    · rw [run1];exact point f1 (by simp [a1,Config.assign]) (by simp [a1,Config.assign])
    · rw [run2];exact point f2 (by simp [a2, a1,Config.assign]) (by simp [a2, a1,Config.assign])
    · rw [run3];exact point f3 (by simp [a3, a2, a1,Config.assign]) (by simp [a3, a2, a1,Config.assign])
    · rw [run4];exact point f4 (by simp [a4, a3, a2, a1,Config.assign]) (by simp [a4, a3, a2, a1,Config.assign])
    · rw [run5];exact point f5 (by simp [a5, a4, a3, a2, a1,Config.assign]) (by simp [a5, a4, a3, a2, a1,Config.assign])
    · rw [run6];exact point f6 (by simp [a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a6, a5, a4, a3, a2, a1,Config.assign])
    · rw [run7];exact point f7 (by simp [a7, a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a7, a6, a5, a4, a3, a2, a1,Config.assign])
    · rw [run8];exact point f8 (by simp [a8, a7, a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a8, a7, a6, a5, a4, a3, a2, a1,Config.assign])
  · intro j hj;interval_cases j
    · rw [run0];exact active hp _ (by rw [pc0];omega) (by rw [pc0];omega)
    · rw [run1];exact active hp _ (by rw [pc1];omega) (by rw [pc1];omega)
    · rw [run2];exact active hp _ (by rw [pc2];omega) (by rw [pc2];omega)
    · rw [run3];exact active hp _ (by rw [pc3];omega) (by rw [pc3];omega)
    · rw [run4];exact active hp _ (by rw [pc4];omega) (by rw [pc4];omega)
    · rw [run5];exact active hp _ (by rw [pc5];omega) (by rw [pc5];omega)
    · rw [run6];exact active hp _ (by rw [pc6];omega) (by rw [pc6];omega)
    · rw [run7];exact active hp _ (by rw [pc7];omega) (by rw [pc7];omega)

set_option maxHeartbeats 2000000 in
private theorem missRun {w pc sb fb N id : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) 
    (hw : 0<w) (sl : 128 ≤ sb) (sep : sb+N≤fb) (cap : fb+N≤2^w) (iok : id<N) (hp : At P pc (code pc))
    (cp : c.pc=pc) (r46 : (c.mem 46).toNat=sb) (r47 : (c.mem 47).toNat=fb) (r55 : (c.mem 55).toNat=id)
    (flag : c.mem (fb+id)=0)  :
    let S : Finset ℕ:=insert (sb+id) (insert (fb+id) scratch)
    let out:=run P ω c 10
    out.pc=pc+12 ∧ out.mem 56=word (low (ω c.coinPos)) ∧ out.coinPos=c.coinPos+1 ∧ out.mem (fb+id)=1 ∧ out.mem (sb+id)=word (low (ω c.coinPos)) ∧
      (∀ j ≤ 10,let u:=run P ω c j
        u.input=c.input ∧ u.output=c.output ∧ c.coinPos≤u.coinPos ∧ u.coinPos≤c.coinPos+1 ∧
        (∀a,a∉S → u.mem a=c.mem a) ∧ u.written⊆c.written∪S ∧ usedCells u≤usedCells c+S.card) ∧
      ∀ j<10,let u:=run P ω c j
        pc≤u.pc ∧ u.pc<pc+12 ∧ ¬ IsCompleted P u := by
  intro S out
  have p14 : ((c.mem 46)+(c.mem 55)).toNat=sb+id:=by rw [BitVec.toNat_add,r46,r55,Nat.mod_eq_of_lt (by omega)]
  have p15 : ((c.mem 47)+(c.mem 55)).toNat=fb+id:=by rw [BitVec.toNat_add,r47,r55,Nat.mod_eq_of_lt (by omega)]
  have atI (j : ℕ) (h : j<12) := hp j h
  have not56 (q : ℕ) (H : 56<q) : q≠14 ∧ q≠15 ∧ q≠16 ∧ q≠17 ∧ q≠56 :=by omega
  rcases not56 (sb+id) (by omega) with ⟨ds14,ds15,ds16,ds17,ds56⟩
  rcases not56 (fb+id) (by omega) with ⟨dg14,dg15,dg16,dg17,dg56⟩
  have planes : sb≠fb :=by omega
  have dis : sb+id≠fb+id :=by omega
  have f0 : Frame S c c:=initial S c
  have run0 : run P ω c 0=c:=rfl
  have pc0 : c.pc=pc+0:=cp
  let a1:=c.assign 14 (c.mem 46+c.mem 55)
  have ins1 : P[pc+0]?=some (.add 14 46 55):=atI 0 (by decide)
  have run1 : run P ω c 1=a1 := by
    rw [advance P ω c 0,run0]
    simp only [step,pc0,ins1]
    simp [a1,Config.assign,cp]
  have pc1 : a1.pc=pc+1:=by simp [a1,Config.assign,cp ]
  have f1 : Frame S c a1:=assignment f0 14 _ (by simp [S,scratch])
  let a2:=a1.assign 15 (c.mem 47+c.mem 55)
  have ins2 : P[pc+1]?=some (.add 15 47 55):=atI 1 (by decide)
  have run2 : run P ω c 2=a2 := by
    rw [advance P ω c 1,run1]
    simp only [step,pc1,ins2]
    simp [a2,a1,Config.assign,cp,Function.update_of_ne]
  have pc2 : a2.pc=pc+2:=by simp [a2,a1,Config.assign,cp ]
  have f2 : Frame S c a2:=assignment f1 15 _ (by simp [S,scratch])
  let a3:=a2.assign 16 1
  have ins3 : P[pc+2]?=some (.one 16):=atI 2 (by decide)
  have run3 : run P ω c 3=a3 := by
    rw [advance P ω c 2,run2]
    simp only [step,pc2,ins3]
    simp [a3,a2,a1,Config.assign,cp]
  have pc3 : a3.pc=pc+3:=by simp [a3,a2,a1,Config.assign,cp ]
  have f3 : Frame S c a3:=assignment f2 16 _ (by simp [S,scratch])
  let a4:=a3.assign 17 0
  have ins4 : P[pc+3]?=some (.load 17 15):=atI 3 (by decide)
  have run4 : run P ω c 4=a4 := by
    rw [advance P ω c 3,run3]
    simp only [step,pc3,ins4]
    simp [a4,a3,a2,a1,Config.assign,cp,p15,flag,Function.update_of_ne,dg14,dg15,dg16]
  have pc4 : a4.pc=pc+4:=by simp [a4,a3,a2,a1,Config.assign,cp ]
  have f4 : Frame S c a4:=assignment f3 17 _ (by simp [S,scratch])
  let a5:=a4.assign 17 (-1)
  have ins5 : P[pc+4]?=some (.sub 17 17 16):=atI 4 (by decide)
  have run5 : run P ω c 5=a5 := by
    rw [advance P ω c 4,run4]
    simp only [step,pc4,ins5]
    simp [a5,a4,a3,a2,a1,Config.assign,cp,Function.update_of_ne]
  have pc5 : a5.pc=pc+5:=by simp [a5,a4,a3,a2,a1,Config.assign,cp ]
  have f5 : Frame S c a5:=assignment f4 17 _ (by simp [S,scratch])
  let a6:={a5 with pc:=pc+8}
  have ins6 : P[pc+5]?=some (.bltz 17 (pc+8)):=atI 5 (by decide)
  have run6 : run P ω c 6=a6 := by
    rw [advance P ω c 5,run5]
    simp only [step,pc5,ins6]
    have neg : (-(1#w)).msb=true:=by rw [BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
    simp [a6,a5,a4,a3,a2,a1,Config.assign,cp,neg]
  have pc6 : a6.pc=pc+8:=by simp [a6]
  have f6 : Frame S c a6:=f5
  let a7:={a6.assign 56 (ω c.coinPos) with coinPos:=c.coinPos+1}
  have ins7 : P[pc+8]?=some (.coin 56):=atI 8 (by decide)
  have run7 : run P ω c 7=a7 := by
    rw [advance P ω c 6,run6]
    simp only [step,pc6,ins7]
    simp [a7,a6,a5,a4,a3,a2,a1,Config.assign,cp]
  have pc7 : a7.pc=pc+9:=by simp [a7,a6,a5,a4,a3,a2,a1,Config.assign,cp ]
  have f7 : Frame S c a7:=assignment f6 56 _ (by simp [S,scratch])
  let a8:=a7.assign 56 (word (low (ω c.coinPos)))
  have ins8 : P[pc+9]?=some (.band 56 56 16):=atI 9 (by decide)
  have run8 : run P ω c 8=a8 := by
    rw [advance P ω c 7,run7]
    simp only [step,pc7,ins8]
    simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,masked,Function.update_of_ne]
  have pc8 : a8.pc=pc+10:=by simp [a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp ]
  have f8 : Frame S c a8:=assignment f7 56 _ (by simp [S,scratch])
  let a9:=a8.assign (sb+id) (word (low (ω c.coinPos)))
  have ins9 : P[pc+10]?=some (.store 14 56):=atI 10 (by decide)
  have run9 : run P ω c 9=a9 := by
    rw [advance P ω c 8,run8]
    simp only [step,pc8,ins9]
    simp [a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,p14,Function.update_of_ne]
  have pc9 : a9.pc=pc+11:=by simp [a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp ]
  have f9 : Frame S c a9:=assignment f8 (sb+id) _ (by simp [S])
  let a10:=a9.assign (fb+id) 1
  have ins10 : P[pc+11]?=some (.store 15 16):=atI 11 (by decide)
  have run10 : run P ω c 10=a10 := by
    rw [advance P ω c 9,run9]
    simp only [step,pc9,ins10]
    simp [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,p15,Function.update_of_ne,Ne.symm ds15,Ne.symm ds16]
  have pc10 : a10.pc=pc+12:=by simp [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp ]
  have f10 : Frame S c a10:=assignment f9 (fb+id) _ (by simp [S])
  have sideHigh : 56<sb+id:=by omega
  have flagHigh : 56<fb+id:=by omega
  have neq : sb+id≠fb+id:=by omega
  have clean (j : ℕ) (h : 56<j) : j≠14 ∧ j≠15 ∧ j≠16 ∧ j≠17 ∧ j≠56 :=by omega
  rcases clean _ sideHigh with ⟨s14,s15,s16,s17,s56⟩
  rcases clean _ flagHigh with ⟨g14,g15,g16,g17,g56⟩
  have val : a10.mem 56=word (low (ω c.coinPos)):=by simp [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,Function.update_of_ne,Ne.symm s56,Ne.symm g56]
  have finalFlag : a10.mem (fb+id)=1:=by simp [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp]
  have finalSide : a10.mem (sb+id)=word (low (ω c.coinPos)):=by simp [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign,cp,Function.update_of_ne,planes]
  have coin : a10.coinPos=c.coinPos+1:=by simp [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,Config.assign]
  have fin : out=a10:=run10
  refine ⟨fin ▸ pc10,fin ▸ val,fin ▸ coin,fin ▸ finalFlag,fin ▸ finalSide,?_,?_⟩
  · intro j hj;interval_cases j
    · rw [run0];exact point f0 (by simp) (by simp)
    · rw [run1];exact point f1 (by simp [a1,Config.assign]) (by simp [a1,Config.assign])
    · rw [run2];exact point f2 (by simp [a2, a1,Config.assign]) (by simp [a2, a1,Config.assign])
    · rw [run3];exact point f3 (by simp [a3, a2, a1,Config.assign]) (by simp [a3, a2, a1,Config.assign])
    · rw [run4];exact point f4 (by simp [a4, a3, a2, a1,Config.assign]) (by simp [a4, a3, a2, a1,Config.assign])
    · rw [run5];exact point f5 (by simp [a5, a4, a3, a2, a1,Config.assign]) (by simp [a5, a4, a3, a2, a1,Config.assign])
    · rw [run6];exact point f6 (by simp [a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a6, a5, a4, a3, a2, a1,Config.assign])
    · rw [run7];exact point f7 (by simp [a7]) (by simp [a7])
    · rw [run8];exact point f8 (by simp [a8, a7, a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a8, a7, a6, a5, a4, a3, a2, a1,Config.assign])
    · rw [run9];exact point f9 (by simp [a9, a8, a7, a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a9, a8, a7, a6, a5, a4, a3, a2, a1,Config.assign])
    · rw [run10];exact point f10 (by simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,Config.assign]) (by simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,Config.assign])
  · intro j hj;interval_cases j
    · rw [run0];exact active hp _ (by rw [pc0];omega) (by rw [pc0];omega)
    · rw [run1];exact active hp _ (by rw [pc1];omega) (by rw [pc1];omega)
    · rw [run2];exact active hp _ (by rw [pc2];omega) (by rw [pc2];omega)
    · rw [run3];exact active hp _ (by rw [pc3];omega) (by rw [pc3];omega)
    · rw [run4];exact active hp _ (by rw [pc4];omega) (by rw [pc4];omega)
    · rw [run5];exact active hp _ (by rw [pc5];omega) (by rw [pc5];omega)
    · rw [run6];exact active hp _ (by rw [pc6];omega) (by rw [pc6];omega)
    · rw [run7];exact active hp _ (by rw [pc7];omega) (by rw [pc7];omega)
    · rw [run8];exact active hp _ (by rw [pc8];omega) (by rw [pc8];omega)
    · rw [run9];exact active hp _ (by rw [pc9];omega) (by rw [pc9];omega)

open DynApproxIdx.Main.NativeLazyParseSide DynBrooks
open scoped ENNReal
private theorem flipLow {w : ℕ} (hw : 0<w) (z : BitVec w) : low (z^^^1)=Bool.not (low z) := by
  simp [low,hw]
private def flipWord (w : ℕ) : BitVec w ≃ BitVec w :=
  ⟨fun z=>z^^^1,fun z=>z^^^1,fun z=>by simp,fun z=>by simp⟩
private theorem fair : FairWordSideSpec := by
  intro w hw
  classical
  let μ:=PMF.uniformOfFintype (BitVec w)
  let ν:=μ.map low
  have symmetry (b : Bool) : ν b=ν (!b) := by
    change μ.map low b=μ.map low (!b)
    simp only [PMF.map_apply,tsum_fintype]
    let f : BitVec w→ℝ≥0∞:=fun z=>if b=low z then μ z else 0
    trans (∑ z : BitVec w,f ((flipWord w) z))
    · rw [Equiv.sum_comp (flipWord w) f];apply Finset.sum_congr rfl;intro z _;unfold f;split <;> simp_all
    
    apply Finset.sum_congr rfl
    intro z hz
    change (if b=low (z^^^1) then μ (z^^^1) else 0)=_
    rw [flipLow hw]
    simp only [μ,PMF.uniformOfFintype_apply]
    cases b <;> cases low z <;> rfl
  have equal : ν false=ν true:=symmetry false
  have total : ν false+ν true=1:=by simpa [tsum_fintype,add_comm] using ν.tsum_coe
  have fin0 := ν.apply_ne_top false
  have fin1 := ν.apply_ne_top true
  have re:=congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add fin0 fin1,ENNReal.toReal_one,←equal] at re
  ext b
  change ν b=_
  rw [PMF.uniformOfFintype_apply,Fintype.card_bool]
  apply (ENNReal.toReal_eq_toReal_iff' (ν.apply_ne_top b) (by norm_num)).mp
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast]
  cases b <;> try rw [←equal]
  all_goals push_cast;linarith

private theorem fetch : NativeLazySideSpec := by
  intro w pc sb fb N id known P ω c hw sl sep cap hi hp cp rs rf ri all
  dsimp only
  have item:=all id hi
  cases eq : known id with
  | none =>
    rw [eq] at item
    obtain ⟨exit,val,coins,flag,bit,pref,inside⟩:=missRun P ω c hw sl sep cap hi hp cp rs rf ri item
    refine ⟨exit,val,coins,?_,pref,inside⟩
    refine cacheUpdate hi sl sep all flag bit ?_
    intro j large ns nf
    have away : j∉insert (sb+id) (insert (fb+id) scratch):=by simp [scratch,ns,nf];omega
    exact (pref 10 (by decide)).2.2.2.2.1 j away
  | some b =>
    rw [eq] at item
    obtain ⟨exit,val,coins,flag,bit,pref,inside⟩:=hitRun P ω c b hw sl sep cap hi hp cp rs rf ri item.1 item.2
    refine ⟨exit,val,coins,?_,pref,inside⟩
    refine cacheUpdate hi sl sep all flag bit ?_
    intro j large _ _
    have away : j∉scratch:=by simp [scratch];omega
    exact (pref 8 (by decide)).2.2.2.2.1 j away

theorem solution : NativeLazySideSpec ∧ FairWordSideSpec := by exact ⟨fetch,fair⟩
