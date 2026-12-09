-- Prove2me | solution 1 for DynApproxIdx.Main.balanced_native_execution
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:33:11.117462+00:00
-- url     : https://prove2.me/submissions/4d966e79-35dd-4903-833d-391194fd2633

import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep
import Theorems.hex_ce.hex_78.Thm_DynApproxIdx_Main_oracle_binary_pivot
import Theorems.hex_ce.hex_47.Thm_DynApproxIdx_Main_balanced_bucket_report

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

section
namespace DynApproxIdx.Main.OracleBlocks

open DynBrooks

/-- Natural-number view of an oracle-machine state at a block boundary. -/
structure NState where
  pc : ℕ
  mem : ℕ → ℕ
  input : List ℕ
  output : List ℕ
  calls : ℕ

inductive Op where
  | one (i : ℕ)
  | add (i j k : ℕ)
  | sub (i j k : ℕ)
  | load (i j : ℕ)
  | store (i j : ℕ)
  | write (i : ℕ)
  | read (i : ℕ)
  | jump (target : ℕ)
  | ltJump (i j target : ℕ)
  deriving DecidableEq

def Op.code : Op → Program
  | .one i => [.one i]
  | .add i j k => [.add i j k]
  | .sub i j k => [.sub i j k]
  | .load i j => [.load i j]
  | .store i j => [.store i j]
  | .write i => [.write i]
  | .read i => [.read i]
  | .jump t => [.jmp t]
  | .ltJump i j t => [.sub 29 i j, .bltz 29 t]

def NState.put (s : NState) (i x : ℕ) : NState :=
  {s with pc := s.pc+1, mem := Function.update s.mem i x}

def Op.eval (m : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) : Op → NState
  | .one i => s.put i 1
  | .add i j k => s.put i (s.mem j+s.mem k)
  | .sub i j k => s.put i (s.mem j-s.mem k)
  | .load i j => s.put i (s.mem (s.mem j))
  | .store i j => s.put (s.mem i) (s.mem j)
  | .write i => {s with pc:=s.pc+1,output:=s.output++[s.mem i]}
  | .read i =>
    match s.input with
    | [] => {(s.put i (oracleReply m f s.output)) with calls:=s.calls+1}
    | x::xs => {(s.put i x) with input:=xs}
  | .jump t => {s with pc:=t}
  | .ltJump i j t => {s with pc:=if s.mem i < s.mem j then t else s.pc+2}

/-- Those registers clobbered by the pivot or the two-instruction comparison. -/
def Visible (r : ℕ) : Prop := r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 29

def Encodes {w : ℕ} (a : Config w × ℕ) (s : NState) : Prop :=
  a.1.pc=s.pc ∧ a.1.input=s.input ∧ a.1.output=s.output ∧ a.2=s.calls ∧
    ∀ r, Visible r → a.1.mem r = BitVec.ofNat w (s.mem r)

/-- Sufficient local conditions for natural arithmetic and addressing to agree with execution
at the chosen width. Temporary comparison results may wrap. -/
def Op.Valid (w : ℕ) (s : NState) : Op → Prop
  | .one _ | .read _ | .jump _ => True
  | .add _ j k => Visible j ∧ Visible k
  | .sub _ j k => Visible j ∧ Visible k ∧ s.mem k ≤ s.mem j
  | .load _ j => Visible j ∧ Visible (s.mem j) ∧ s.mem j < 2^w
  | .store i j => Visible i ∧ Visible j ∧ s.mem i < 2^w
  | .write i => Visible i ∧ s.mem i < 2^w
  | .ltJump i j _ => Visible i ∧ Visible j ∧ s.mem i < 2^(w-1) ∧ s.mem j < 2^(w-1)

end DynApproxIdx.Main.OracleBlocks
end

section
namespace DynApproxIdx.Main.NativeSweep
open BalancedRefinement
abbrev validSeg (m : ℕ) (I : Seg) := I.1 < I.2 ∧ I.2 ≤ m
abbrev cells (I : Seg) := List.range' I.1 (I.2-I.1)
abbrev cover (L : List Seg) := L.flatMap cells

theorem firstTrue_spec (p : ℕ → Bool) (lo hi n : ℕ) (hle : lo ≤ hi)
    (hlen : hi+1-lo ≤ 2^n) (hp : p hi=true)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → p a=true → p b=true) :
    let j := firstTrue p lo hi n
    lo ≤ j ∧ j ≤ hi ∧ p j=true ∧ ∀ x, lo ≤ x → x < j → p x=false := by
  induction n generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hlen
    have := (show lo=hi by omega)
    simp_all [firstTrue]
  | succ n ih =>
    simp only [firstTrue]
    split
    · rename_i h
      let mid := (lo+hi)/2
      have hmid : lo ≤ mid ∧ mid < hi := by dsimp [mid];omega
      rw [pow_succ] at hlen
      by_cases good : p mid=true
      · rw [if_pos good]
        obtain ⟨hl,hr,hit,least⟩ := ih lo mid hmid.1 (by dsimp [mid]; omega) good
          (by intro a b ha hab hb;exact mono a b ha hab (by omega))
        exact ⟨hl,hr.trans hmid.2.le,hit,least⟩
      · rw [if_neg good]
        obtain ⟨hl,hr,hit,least⟩ := ih (mid+1) hi hmid.2 (by dsimp [mid];omega) hp
          (by intro a b ha hab hb;exact mono a b (by omega) hab hb)
        refine ⟨hmid.1.trans ((Nat.le_succ mid).trans hl),hr,hit,?_⟩
        intro x hx hx'
        by_cases H : x ≤ mid
        · apply Bool.eq_false_iff.mpr
          intro hpx; exact good (mono x mid hx H hmid.2.le hpx)
        · exact least x (by omega) hx'
    · rename_i h
      have : lo=hi := by omega
      simp_all

theorem pivot_spec {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) :
    I.1 < pivot m f I ∧ pivot m f I ≤ I.2 ∧ f I.1 (pivot m f I) = wt f I ∧
    ∀ x, I.1 < x → x < pivot m f I → f I.1 x < wt f I := by
  have powBound : m ≤ 2^Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have N := H.2.2.2.1
  obtain ⟨hl,hr,hf,least⟩ := firstTrue_spec (fun j => decide (wt f I ≤ f I.1 j)) (I.1+1) I.2
    (Nat.clog 2 m) V.1 (by omega) (by simp) (by
      intro a b ha hab hb
      simp only [decide_eq_true_eq]
      exact fun he => he.trans (N I.1 a I.1 b le_rfl (by omega) hab (hb.trans V.2)))
  change I.1+1 ≤ pivot m f I at hl
  change pivot m f I ≤ I.2 at hr
  have high : wt f I ≤ f I.1 (pivot m f I) := of_decide_eq_true hf
  refine ⟨hl,hr,le_antisymm (N _ _ _ _ le_rfl hl hr V.2) high,?_⟩
  intro x hx hx'
  exact lt_of_not_ge (of_decide_eq_false (least x hx hx'))

theorem first_stable {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) :
    ¬canSplit m f (I.1,pivot m f I) := by
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  have V' : validSeg m (I.1,pivot m f I) := ⟨hl,hr.trans V.2⟩
  obtain ⟨hl',hr',hf',_⟩ := pivot_spec H (I.1,pivot m f I) V'
  rintro ⟨Hlt,_⟩
  have loo := least _ hl' Hlt
  change f I.1 (pivot m f (I.1,pivot m f I))=f I.1 (pivot m f I) at hf'
  omega

theorem cells_split (a c b : ℕ) (h1 : a ≤ c) (h2 : c ≤ b) :
    cells (a,c) ++ cells (c,b) = cells (a,b) := by
  change List.range' a (c-a) ++ List.range' c (b-c)=List.range' a (b-a)
  have he : a+1*(c-a)=c := by omega
  have hl : (c-a)+(b-c)=b-a := by omega
  simpa only [he,hl] using (List.range'_append (s:=a) (m:=c-a) (n:=b-c) (step:=1))

theorem keep_cells (a b : ℕ) : cover (keepPiece a b)=cells (a,b) := by
  by_cases h : a < b
  · simp [cover,keepPiece,cells,h]
  · simp [cover,keepPiece,cells,h,show b-a=0 by omega]

theorem smaller_spec {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) (hw : 0 < wt f I) (hs : ¬canSplit m f I) :
    (∀ x∈smaller m f I, validSeg m x ∧ wt f x < wt f I) ∧
      (smaller m f I).length ≤ 3 ∧ cover (smaller m f I)=cells I := by
  let p := pivot m f I
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  change I.1 < p at hl; change p ≤ I.2 at hr
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change x∈keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2 at hx
    rcases List.mem_append.mp hx with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · unfold keepPiece at hx
        split at hx
        · rename_i h; obtain rfl := List.mem_singleton.mp hx
          exact ⟨⟨h,by omega⟩,least _ h (by omega)⟩
        · simp at hx
      · obtain rfl := List.mem_singleton.mp hx
        have h1 : p-1 < m := by omega
        have hz := H.2.2.2.2.2 (p-1) h1
        rw [show p-1+1=p by omega] at hz
        exact ⟨⟨by omega,hr.trans V.2⟩,by change f (p-1) p < wt f I; rwa [hz]⟩
    · unfold keepPiece at hx
      split at hx
      · rename_i h; obtain rfl := List.mem_singleton.mp hx
        have upper := H.2.2.2.1 p I.2 I.1 I.2 hl.le h le_rfl V.2
        have ne : f p I.2 ≠ wt f I := fun he => hs ⟨h,he⟩
        exact ⟨⟨h,V.2⟩,lt_of_le_of_ne upper ne⟩
      · simp at hx
  · simp only [smaller,List.length_append,List.length_singleton]
    unfold keepPiece; split <;> split <;> simp
  · change cover (keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2)=cells I
    simp only [cover,List.flatMap_append,List.flatMap_singleton,keep_cells]
    rw [cells_split _ _ _ (by omega) (by omega),cells_split _ _ _ hl.le hr]

theorem zero_stable {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) (hw : wt f I=0) (hs : ¬canSplit m f I) :
    I.2=I.1+1 := by
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  have he : pivot m f I=I.1+1 := by
    by_contra hn
    have hh := least (I.1+1) (by omega) (by omega)
    omega
  by_contra h
  have hlt : pivot m f I < I.2 := by omega
  have hsmall := H.2.2.2.1 (pivot m f I) I.2 I.1 I.2 hl.le hlt le_rfl V.2
  exact hs ⟨hlt,by change f (pivot m f I) I.2=f I.1 I.2;change f I.1 I.2=0 at hw;omega⟩

theorem desc_congr {F G : Bins} (v : ℕ) (e : ∀ j<v, F j = G j) :
    descendingBuckets F v = descendingBuckets G v := by
  induction v with
  | zero => rfl
  | succ v ih => simp only [descendingBuckets, e v (by omega), ih (fun j hj => e j (by omega))]

theorem insert_one (F : Bins) (I : Seg) (j v : ℕ) (hj : j<v) :
    (descendingBuckets (Function.update F j (I::F j)) v).Perm (I::descendingBuckets F v) := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases h : v=j
    · subst j
      rw [descendingBuckets, Function.update_self, desc_congr v (G:=F) (fun u hu => Function.update_of_ne (by omega) _ _)]
      exact .refl _
    · simp only [descendingBuckets,Function.update_of_ne h]
      exact ((ih (by omega)).append_left (F v)).trans (List.perm_middle ..)

theorem insert_spec (f : ℕ → ℕ → ℕ) (v : ℕ) (F : Bins) (ps : List Seg)
    (hF : ∀ j < v, ∀ I ∈ F j, wt f I = j) (hp : ∀ I ∈ ps, wt f I < v) :
    (descendingBuckets (insertPieces f F ps) v).Perm (ps ++ descendingBuckets F v) ∧
    ∀ j < v, ∀ I ∈ insertPieces f F ps j, wt f I = j := by
  induction ps generalizing F with
  | nil => exact ⟨.refl _, hF⟩
  | cons I ps ih =>
    let F' := Function.update F (wt f I) (I :: F (wt f I))
    have hb (j) (hj : j<v) : ∀ x∈F' j, wt f x=j := by
      by_cases h : j=wt f I
      · subst j; simp only [F',Function.update_self,List.forall_mem_cons]; exact ⟨trivial,hF _ hj⟩
      · simpa only [F',Function.update_of_ne h] using hF j hj
    obtain ⟨pm,good⟩ := ih F' hb (fun J h => hp _ (.tail _ h))
    refine ⟨pm.trans ?_,good⟩
    have one := insert_one F I (wt f I) v (hp I (by simp))
    exact (one.append_left ps).trans (List.perm_middle ..)

theorem part_perm {m : ℕ} {a b : List Seg} (pm : a.Perm b) (hb : IsIntervalPartition m b) :
    IsIntervalPartition m a := ⟨fun I h => hb.1 I (pm.mem_iff.mp h),(pm.flatMap_right cells).trans hb.2⟩

theorem part_replace {m : ℕ} {I : Seg} {rest ps : List Seg}
    (old : IsIntervalPartition m (I::rest)) (hp : ∀ x∈ps, validSeg m x)
    (hc : cover ps = cells I) : IsIntervalPartition m (ps++rest) := by
  refine ⟨?_,?_⟩
  · intro j h
    rcases List.mem_append.mp h with h|h
    · exact hp j h
    · exact old.1 j (.tail _ h)
  · change (cover (ps++rest)).Perm _
    simpa only [cover,List.flatMap_append,List.flatMap_cons,hc] using old.2

end DynApproxIdx.Main.NativeSweep
end

section
open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.OracleBlocks
set_option linter.unusedSimpArgs false
namespace DynApproxIdx.Main.NativeExec
open BalancedRefinement NativeSweep
set_option linter.unnecessarySeqFocus false
theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

theorem natSign {w : ℕ} (a b : ℕ) (ha : a<2^(w-1)) (hb : b<2^(w-1)) :
    (BitVec.ofNat w a - BitVec.ofNat w b).msb = decide (a<b) := by
  have monot := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  have ha' := lt_of_lt_of_le ha monot
  have hb' := lt_of_lt_of_le hb monot
  have aw : (BitVec.ofNat w a).toNat = a := Nat.mod_eq_of_lt ha'
  have bw : (BitVec.ofNat w b).toNat = b := Nat.mod_eq_of_lt hb'
  rw [difference_sign,aw,bw]
  simp only [BitVec.msb_eq_decide,aw,bw,decide_eq_decide]
  omega


theorem update_mem {w : ℕ} (a : ℕ → BitVec w) (s : ℕ → ℕ)
    (enc : ∀ r, Visible r → a r=BitVec.ofNat w (s r)) (i v : ℕ) :
    ∀ r, Visible r → Function.update a i (BitVec.ofNat w v) r =
      BitVec.ofNat w (Function.update s i v r) := by
  intro r hr
  by_cases eq : r=i
  · subst r; simp
  · simpa only [Function.update_of_ne eq] using enc r hr

theorem update_one {w : ℕ} (a : ℕ → BitVec w) (s : ℕ → ℕ)
    (enc : ∀ r, Visible r → a r=BitVec.ofNat w (s r)) (i : ℕ) :
    ∀ r, Visible r → Function.update a i 1 r = BitVec.ofNat w (Function.update s i 1 r) :=
  update_mem a s enc i 1

theorem ofNat_sub_valid {w a b : ℕ} (h : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a-b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [BitVec.ofNat_add]

theorem block_step {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (s : NState) (a : Config w × ℕ) (op : OracleBlocks.Op)
    (block : ∀ i < op.code.length, P[s.pc+i]?=op.code[i]?)
    (enc : Encodes a s) (valid : op.Valid w s) :
    Encodes ((oStep P ω m f)^[op.code.length] a) (op.eval m f s) ∧
      ((oStep P ω m f)^[op.code.length] a).1.coinPos = a.1.coinPos := by
  obtain ⟨c,cnt⟩ := a
  obtain ⟨pc,inp,out,count,mem⟩ := enc
  change c.pc=s.pc at pc
  change c.input=s.input at inp
  change c.output=s.output at out
  change cnt=s.calls at count
  change ∀ r, Visible r → c.mem r=BitVec.ofNat w (s.mem r) at mem
  cases op with
  | one i =>
    have fetch : P[c.pc]?=some (.one i) := by rw [pc];exact block 0 (by simp [Op.code])
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    exact update_one c.mem s.mem mem i
  | add i j k =>
    have fetch : P[c.pc]?=some (.add i j k) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vj,vk⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem j vj,mem k vk,←BitVec.ofNat_add]; exact update_mem _ _ mem _ _
  | sub i j k =>
    have fetch : P[c.pc]?=some (.sub i j k) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vj,vk,le⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem j vj,mem k vk,ofNat_sub_valid le]; exact update_mem _ _ mem _ _
  | load i j =>
    have fetch : P[c.pc]?=some (.load i j) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vj,vp,cap⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem j vj,show (BitVec.ofNat w (s.mem j)).toNat=s.mem j from Nat.mod_eq_of_lt cap,mem _ vp]; exact update_mem _ _ mem _ _
  | store i j =>
    have fetch : P[c.pc]?=some (.store i j) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vi,vj,cap⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem i vi,show (BitVec.ofNat w (s.mem i)).toNat=s.mem i from Nat.mod_eq_of_lt cap,mem j vj]; exact update_mem _ _ mem _ _
  | write i =>
    have fetch : P[c.pc]?=some (.write i) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vi,cap⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    exact ⟨by rw [mem i vi,show (BitVec.ofNat w (s.mem i)).toNat=s.mem i from Nat.mod_eq_of_lt cap],mem⟩
  | read i =>
    have fetch : P[c.pc]?=some (.read i) := by rw [pc];exact block 0 (by simp [Op.code])
    cases hi : s.input with
    | nil =>
      have ci : c.input=[] := inp.trans hi
      simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,ci,fetch,
        Option.some.injEq,Instr.read.injEq,exists_eq',and_self,if_true,step,feed,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put,hi]
      simp only [pc,inp,hi,out,count,eq_self,true_and,and_true]
      exact update_mem c.mem s.mem mem _ _
    | cons x xs =>
      have ci : c.input=x::xs := inp.trans hi
      simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,ci,fetch,
        Option.some.injEq,Instr.read.injEq,List.cons_ne_nil,and_false,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put,hi]
      simp only [pc,out,count,eq_self,true_and,and_true]
      exact update_mem c.mem s.mem mem _ _
  | jump t =>
    have fetch : P[c.pc]?=some (.jmp t) := by rw [pc];exact block 0 (by simp [Op.code])
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    exact mem
  | ltJump i j target =>
    obtain ⟨vi,vj,ci,cj⟩ := valid
    have fst : P[c.pc]?=some (.sub 29 i j) := by rw [pc];exact block 0 (by simp [Op.code])
    have snd : P[c.pc+1]?=some (.bltz 29 target) := by rw [pc];exact block 1 (by simp [Op.code])
    have sign : (c.mem i-c.mem j).msb=decide (s.mem i < s.mem j) := by rw [mem i vi,mem j vj];exact natSign _ _ ci cj
    have sf : ∀ r, Visible r → Function.update c.mem 29 (c.mem i-c.mem j) r=BitVec.ofNat w (s.mem r) :=
      fun r hr => (Function.update_of_ne hr.2.2.2 _ _).trans (mem r hr)
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_succ_apply,Function.iterate_zero,id_eq,oStep,IsCompleted,fst,snd,step,Config.assign,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,Function.update_self,sign]
    split <;> rename_i h
    · have h' := of_decide_eq_true h
      simpa [Encodes,OracleBlocks.Op.eval,h',inp,out,count] using sf
    · have h' : ¬s.mem i < s.mem j := by simpa using h
      simpa [Encodes,OracleBlocks.Op.eval,h',pc,inp,out,count,Nat.add_assoc] using sf


def MachinePath (w m : ℕ) (f : ℕ → ℕ → ℕ) (s t : NState) (ticks : ℕ) : Prop :=
  ∀ (ω : ℕ → BitVec w) (a : Config w × ℕ), Encodes a s →
    Encodes ((oStep balancedOracleProgram ω m f)^[ticks] a) t ∧
    ((oStep balancedOracleProgram ω m f)^[ticks] a).1.coinPos=a.1.coinPos

theorem pathTrans {w m : ℕ} {f : ℕ → ℕ → ℕ} {s t u : NState} {x y : ℕ}
    (a : MachinePath w m f s t x) (b : MachinePath w m f t u y) : MachinePath w m f s u (x+y) := by
  intro ω z enc
  obtain ⟨mid,coin⟩ := a ω z enc
  obtain ⟨fin,coin'⟩ := b ω _ mid
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact ⟨fin,coin'.trans coin⟩

def BProc (m : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) (ops : List OracleBlocks.Op) : NState :=
  ops.foldl (fun st op => op.eval m f st) s

def AllValid (w m : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) : List OracleBlocks.Op → Prop
  | [] => True
  | op :: ops => op.Valid w s ∧ AllValid w m f (op.eval m f s) ops

def Linked (pc : ℕ) : List OracleBlocks.Op → Prop
  | [] => True
  | op::ops => (∀ i : Fin op.code.length, balancedOracleProgram[pc+i.val]?=op.code[i.val]?) ∧ Linked (pc+op.code.length) ops

def falls : OracleBlocks.Op → Bool
  | .ltJump _ _ _ | .jump _ => false
  | _ => true

theorem nextpc {op : OracleBlocks.Op} (h : falls op=true) (m f s) :
    (op.eval m f s).pc=s.pc+op.code.length := by
  cases op <;> simp_all [falls,OracleBlocks.Op.code,OracleBlocks.Op.eval,NState.put]
  cases s.input <;> rfl

def Linear : List OracleBlocks.Op → Prop
  | [] | [_] => True
  | op::q::qs => (falls op=true) ∧ Linear (q::qs)

def tickCount (ops : List OracleBlocks.Op) : ℕ := (ops.map (fun op => op.code.length)).sum

theorem pathBB {w m : ℕ} {f : ℕ → ℕ → ℕ} (ops : List OracleBlocks.Op) (s : NState)
    (link : Linked s.pc ops) (valid : AllValid w m f s ops) (lin : Linear ops) :
    MachinePath w m f s (BProc m f s ops) (tickCount ops) := by
  induction ops generalizing s with
  | nil => exact fun _ _ h => ⟨h,rfl⟩
  | cons op ops ih =>
    have step1 : MachinePath w m f s (op.eval m f s) op.code.length :=
      fun ω a enc => block_step balancedOracleProgram ω m f s a op (fun i hi => link.1 ⟨i,hi⟩) enc valid.1
    cases ops with
    | nil => simpa [BProc,tickCount] using step1
    | cons q qs =>
      have pc := nextpc lin.1 m f s
      have tail := ih (op.eval m f s) (pc ▸ link.2) valid.2 lin.2
      exact pathTrans step1 tail

def bb0 : List OracleBlocks.Op := [.read 9,.read 10,.read 11,.one 1,.one 20,.add 20 20 20,.add 20 20 20,.add 20 20 20,.add 20 20 20,.add 20 20 20,.add 17 20 11,.add 17 17 1,.add 18 17 10,.add 18 18 1,.add 19 18 10,.add 19 19 1,.write 1,.write 0,.write 10,.read 12,.add 16 1 0,.add 26 0 1,.add 25 17 26,.store 25 10,.add 25 20 12,.load 27 25,.add 25 18 26,.store 25 27,.add 25 20 12,.store 25 26]
theorem path0 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=0) (valid : AllValid w m f s bb0) :
    MachinePath w m f s (BProc m f s bb0) 30 := by
  apply pathBB
  · rw [pc]
    simp only [bb0,Linked]
    decide
  · exact valid
  · simp [bb0,Linear,falls]

def bb30 : List OracleBlocks.Op := [.add 25 20 12,.load 13 25,.add 25 20 12,.store 25 0,.add 14 0 0,.add 15 0 0,.add 24 13 0]
theorem path30 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=30) (valid : AllValid w m f s bb30) :
    MachinePath w m f s (BProc m f s bb30) 7 := by
  apply pathBB
  · rw [pc]
    simp only [bb30,Linked]
    decide
  · exact valid
  · simp [bb30,Linear,falls]

def bb37 : List OracleBlocks.Op := [.ltJump 0 24 40]
theorem path37 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=37) (valid : AllValid w m f s bb37) :
    MachinePath w m f s (BProc m f s bb37) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb37,Linked]
    decide
  · exact valid
  · simp [bb37,Linear,falls]

def bb39 : List OracleBlocks.Op := [.jump 46]
theorem path39 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=39) (valid : AllValid w m f s bb39) :
    MachinePath w m f s (BProc m f s bb39) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb39,Linked]
    decide
  · exact valid
  · simp [bb39,Linear,falls]

def bb40 : List OracleBlocks.Op := [.add 15 15 1,.ltJump 9 15 163]
theorem path40 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=40) (valid : AllValid w m f s bb40) :
    MachinePath w m f s (BProc m f s bb40) 3 := by
  apply pathBB
  · rw [pc]
    simp only [bb40,Linked]
    decide
  · exact valid
  · simp [bb40,Linear,falls]

def bb43 : List OracleBlocks.Op := [.add 25 18 24,.load 24 25,.jump 37]
theorem path43 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=43) (valid : AllValid w m f s bb43) :
    MachinePath w m f s (BProc m f s bb43) 3 := by
  apply pathBB
  · rw [pc]
    simp only [bb43,Linked]
    decide
  · exact valid
  · simp [bb43,Linear,falls]

def bb46 : List OracleBlocks.Op := [.ltJump 9 15 163]
theorem path46 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=46) (valid : AllValid w m f s bb46) :
    MachinePath w m f s (BProc m f s bb46) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb46,Linked]
    decide
  · exact valid
  · simp [bb46,Linear,falls]

def bb48 : List OracleBlocks.Op := [.ltJump 0 13 51]
theorem path48 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=48) (valid : AllValid w m f s bb48) :
    MachinePath w m f s (BProc m f s bb48) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb48,Linked]
    decide
  · exact valid
  · simp [bb48,Linear,falls]

def bb50 : List OracleBlocks.Op := [.jump 106]
theorem path50 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=50) (valid : AllValid w m f s bb50) :
    MachinePath w m f s (BProc m f s bb50) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb50,Linked]
    decide
  · exact valid
  · simp [bb50,Linear,falls]

def bb51 : List OracleBlocks.Op := [.add 24 13 0,.add 25 18 24,.load 13 25,.sub 2 24 1,.add 25 17 24,.load 21 25,.add 3 24 0,.add 4 21 0,.add 5 12 0]
theorem path51 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=51) (valid : AllValid w m f s bb51) :
    MachinePath w m f s (BProc m f s bb51) 9 := by
  apply pathBB
  · rw [pc]
    simp only [bb51,Linked]
    decide
  · exact valid
  · simp [bb51,Linear,falls]

def bb75 : List OracleBlocks.Op := [.ltJump 3 21 78]
theorem path75 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=75) (valid : AllValid w m f s bb75) :
    MachinePath w m f s (BProc m f s bb75) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb75,Linked]
    decide
  · exact valid
  · simp [bb75,Linear,falls]

def bb77 : List OracleBlocks.Op := [.jump 100]
theorem path77 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=77) (valid : AllValid w m f s bb77) :
    MachinePath w m f s (BProc m f s bb77) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb77,Linked]
    decide
  · exact valid
  · simp [bb77,Linear,falls]

def bb78 : List OracleBlocks.Op := [.write 1,.write 3,.write 21,.read 22,.ltJump 22 12 100]
theorem path78 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=78) (valid : AllValid w m f s bb78) :
    MachinePath w m f s (BProc m f s bb78) 6 := by
  apply pathBB
  · rw [pc]
    simp only [bb78,Linked]
    decide
  · exact valid
  · simp [bb78,Linear,falls]

def bb84 : List OracleBlocks.Op := [.add 25 17 24,.store 25 3,.add 25 19 24,.store 25 3,.add 25 18 24,.store 25 14,.add 14 24 0,.add 23 3 1,.add 25 17 23,.store 25 21,.add 25 18 23,.store 25 13,.add 13 23 0,.add 15 15 1,.add 16 16 1,.jump 46]
theorem path84 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=84) (valid : AllValid w m f s bb84) :
    MachinePath w m f s (BProc m f s bb84) 16 := by
  apply pathBB
  · rw [pc]
    simp only [bb84,Linked]
    decide
  · exact valid
  · simp [bb84,Linear,falls]

def bb100 : List OracleBlocks.Op := [.add 25 19 24,.store 25 3,.add 25 18 24,.store 25 14,.add 14 24 0,.jump 46]
theorem path100 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=100) (valid : AllValid w m f s bb100) :
    MachinePath w m f s (BProc m f s bb100) 6 := by
  apply pathBB
  · rw [pc]
    simp only [bb100,Linked]
    decide
  · exact valid
  · simp [bb100,Linear,falls]

def bb106 : List OracleBlocks.Op := [.ltJump 0 14 110]
theorem path106 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=106) (valid : AllValid w m f s bb106) :
    MachinePath w m f s (BProc m f s bb106) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb106,Linked]
    decide
  · exact valid
  · simp [bb106,Linear,falls]

def bb108 : List OracleBlocks.Op := [.sub 12 12 1,.jump 30]
theorem path108 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=108) (valid : AllValid w m f s bb108) :
    MachinePath w m f s (BProc m f s bb108) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb108,Linked]
    decide
  · exact valid
  · simp [bb108,Linear,falls]

def bb110 : List OracleBlocks.Op := [.add 24 14 0,.add 25 18 24,.load 14 25,.sub 2 24 1,.add 25 17 24,.load 21 25,.add 25 19 24,.load 3 25,.sub 4 3 1,.ltJump 2 4 122]
theorem path110 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=110) (valid : AllValid w m f s bb110) :
    MachinePath w m f s (BProc m f s bb110) 11 := by
  apply pathBB
  · rw [pc]
    simp only [bb110,Linked]
    decide
  · exact valid
  · simp [bb110,Linear,falls]

def bb121 : List OracleBlocks.Op := [.jump 136]
theorem path121 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=121) (valid : AllValid w m f s bb121) :
    MachinePath w m f s (BProc m f s bb121) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb121,Linked]
    decide
  · exact valid
  · simp [bb121,Linear,falls]

def bb122 : List OracleBlocks.Op := [.write 1,.write 2,.write 4,.read 22,.add 26 2 1,.add 25 17 26,.store 25 4,.add 25 20 22,.load 27 25,.add 25 18 26,.store 25 27,.add 25 20 22,.store 25 26,.add 16 16 1]
theorem path122 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=122) (valid : AllValid w m f s bb122) :
    MachinePath w m f s (BProc m f s bb122) 14 := by
  apply pathBB
  · rw [pc]
    simp only [bb122,Linked]
    decide
  · exact valid
  · simp [bb122,Linear,falls]

def bb136 : List OracleBlocks.Op := [.add 26 4 1,.add 25 17 26,.store 25 3,.add 25 20 0,.load 27 25,.add 25 18 26,.store 25 27,.add 25 20 0,.store 25 26,.ltJump 3 21 148]
theorem path136 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=136) (valid : AllValid w m f s bb136) :
    MachinePath w m f s (BProc m f s bb136) 11 := by
  apply pathBB
  · rw [pc]
    simp only [bb136,Linked]
    decide
  · exact valid
  · simp [bb136,Linear,falls]

def bb147 : List OracleBlocks.Op := [.jump 106]
theorem path147 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=147) (valid : AllValid w m f s bb147) :
    MachinePath w m f s (BProc m f s bb147) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb147,Linked]
    decide
  · exact valid
  · simp [bb147,Linear,falls]

def bb148 : List OracleBlocks.Op := [.write 1,.write 3,.write 21,.read 22,.add 26 3 1,.add 25 17 26,.store 25 21,.add 25 20 22,.load 27 25,.add 25 18 26,.store 25 27,.add 25 20 22,.store 25 26,.add 16 16 1,.jump 106]
theorem path148 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=148) (valid : AllValid w m f s bb148) :
    MachinePath w m f s (BProc m f s bb148) 15 := by
  apply pathBB
  · rw [pc]
    simp only [bb148,Linked]
    decide
  · exact valid
  · simp [bb148,Linear,falls]

def bb163 : List OracleBlocks.Op := [.add 22 12 0,.write 0,.write 16]
theorem path163 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=163) (valid : AllValid w m f s bb163) :
    MachinePath w m f s (BProc m f s bb163) 3 := by
  apply pathBB
  · rw [pc]
    simp only [bb163,Linked]
    decide
  · exact valid
  · simp [bb163,Linear,falls]

def bb166 : List OracleBlocks.Op := [.ltJump 0 14 169]
theorem path166 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=166) (valid : AllValid w m f s bb166) :
    MachinePath w m f s (BProc m f s bb166) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb166,Linked]
    decide
  · exact valid
  · simp [bb166,Linear,falls]

def bb168 : List OracleBlocks.Op := [.jump 177]
theorem path168 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=168) (valid : AllValid w m f s bb168) :
    MachinePath w m f s (BProc m f s bb168) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb168,Linked]
    decide
  · exact valid
  · simp [bb168,Linear,falls]

def bb169 : List OracleBlocks.Op := [.sub 2 14 1,.add 25 17 14,.load 21 25,.write 2,.write 21,.add 25 18 14,.load 14 25,.jump 166]
theorem path169 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=169) (valid : AllValid w m f s bb169) :
    MachinePath w m f s (BProc m f s bb169) 8 := by
  apply pathBB
  · rw [pc]
    simp only [bb169,Linked]
    decide
  · exact valid
  · simp [bb169,Linear,falls]

def bb177 : List OracleBlocks.Op := [.ltJump 0 13 182]
theorem path177 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=177) (valid : AllValid w m f s bb177) :
    MachinePath w m f s (BProc m f s bb177) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb177,Linked]
    decide
  · exact valid
  · simp [bb177,Linear,falls]

def bb179 : List OracleBlocks.Op := [.ltJump 0 12 190]
theorem path179 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=179) (valid : AllValid w m f s bb179) :
    MachinePath w m f s (BProc m f s bb179) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb179,Linked]
    decide
  · exact valid
  · simp [bb179,Linear,falls]

def bb181 : List OracleBlocks.Op := [.jump 194]
theorem path181 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=181) (valid : AllValid w m f s bb181) :
    MachinePath w m f s (BProc m f s bb181) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb181,Linked]
    decide
  · exact valid
  · simp [bb181,Linear,falls]

def bb182 : List OracleBlocks.Op := [.sub 2 13 1,.add 25 17 13,.load 21 25,.write 2,.write 21,.add 25 18 13,.load 13 25,.jump 177]
theorem path182 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=182) (valid : AllValid w m f s bb182) :
    MachinePath w m f s (BProc m f s bb182) 8 := by
  apply pathBB
  · rw [pc]
    simp only [bb182,Linked]
    decide
  · exact valid
  · simp [bb182,Linear,falls]

def bb190 : List OracleBlocks.Op := [.sub 12 12 1,.add 25 20 12,.load 13 25,.jump 177]
theorem path190 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=190) (valid : AllValid w m f s bb190) :
    MachinePath w m f s (BProc m f s bb190) 4 := by
  apply pathBB
  · rw [pc]
    simp only [bb190,Linked]
    decide
  · exact valid
  · simp [bb190,Linear,falls]

def bb194 : List OracleBlocks.Op := [.write 22]
theorem path194 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=194) (valid : AllValid w m f s bb194) :
    MachinePath w m f s (BProc m f s bb194) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb194,Linked]
    decide
  · exact valid
  · simp [bb194,Linear,falls]

abbrev rightBase (lam : ℕ) := 33+lam
abbrev nextBase (lam m : ℕ) := rightBase lam+m+1
abbrev pivotBase (lam m : ℕ) := nextBase lam m+m+1
def BucketLayout (k m lam : ℕ) (s : NState) : Prop :=
  s.mem 0=0 ∧ s.mem 1=1 ∧ s.mem 9=k ∧ s.mem 10=m ∧ s.mem 11=lam ∧
  s.mem 17=rightBase lam ∧ s.mem 18=nextBase lam m ∧ s.mem 19=pivotBase lam m ∧ s.mem 20=32

def ChainAt (m lam : ℕ) (s : NState) (p : ℕ) (L : List (ℕ × ℕ)) :=
  BucketChain s.mem (rightBase lam) (nextBase lam m) m p L

def BucketState (m lam : ℕ) (s : NState) (v : ℕ) (F : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ j < v, ChainAt m lam s (s.mem (32+j)) (F j)

def QueryTrace (m : ℕ) (s : NState) : Prop :=
  s.input=[] ∧ ∃ Qs : List (ℕ × ℕ), s.output=Qs.flatMap (fun x => [1,x.1,x.2]) ∧ s.calls=Qs.length ∧
    ∀ q ∈ Qs, q.1 < q.2 ∧ q.2 ≤ m

theorem chainCongr {M M' R N m p L} (c : BucketChain M R N m p L)
    (hc : ∀ i∈L, M' (R+(i.1+1))=M (R+(i.1+1)) ∧ M' (N+(i.1+1))=M (N+(i.1+1))) :
    BucketChain M' R N m p L := by
  induction c with
  | nil => exact .nil
  | cons h1 h2 er tail ih =>
    obtain ⟨r,n⟩ := hc _ (List.mem_cons_self ..)
    apply BucketChain.cons h1 h2 (r.trans er)
    rw [n]
    exact ih (fun i hi => hc i (List.mem_cons_of_mem _ hi))

theorem widthForBuckets {m lam w : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ lam)
    (fits : 6*Nat.clog 2 (m+lam+3) ≤ w) :
    40 + lam + 4*m < 2^(w-1) := by
  let a := m+lam+3
  have large : 6 ≤ a := by dsimp [a];omega
  have bound : a ≤ 2^Nat.clog 2 a := Nat.le_pow_clog (by decide) a
  have logpos : 1 ≤ Nat.clog 2 a := by
    by_contra! h
    have := (show Nat.clog 2 a=0 by omega)
    rw [this,pow_zero] at bound
    omega
  change 6*Nat.clog 2 a ≤ w at fits
  have lower : (2:ℕ)^(Nat.clog 2 a+4) ≤ 2^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at lower
  norm_num at lower
  dsimp [a] at bound lower
  omega

def initNat (k m lam : ℕ) : NState := ⟨0,fun _ => 0,[k,m,lam],[],0⟩

theorem countActive {w k m : ℕ} (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (R N : ℕ)
    (nbase : 32 ≤ N) (capN : N+m+k+1 < 2^(w-1)) (p : ℕ) (L : List (ℕ × ℕ))
    (chain : BucketChain M R N m p L) (s : NState) (z : ℕ) (le : z ≤ k)
    (pc : s.pc=37) (zero : s.mem 0=0) (one : s.mem 1=1) (budget : s.mem 9=k)
    (cursor : s.mem 24=p) (count : s.mem 15=z) (nptr : s.mem 18=N)
    (heap : ∀ i, 32 ≤ i → s.mem i=M i) :
    ∃ (t : NState) (ticks : ℕ), MachinePath w m f s t ticks ∧
      (if k < z+L.length then t.pc=163 ∧ t.mem 15=k+1 ∧ ticks=8*(k-z)+5
       else t.pc=46 ∧ t.mem 15=z+L.length ∧ ticks=8*L.length+3) ∧
      t.output=s.output ∧ t.input=s.input ∧ t.calls=s.calls ∧
      ∀ i, i≠15 → i≠24 → i≠25 → t.mem i=s.mem i := by
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  induction chain generalizing s z with
  | nil =>
    let a := BProc m f s bb37
    have sa : MachinePath w m f s a 2 := path37 pc (by simp [AllValid,bb37,OracleBlocks.Op.Valid,Visible,zero,cursor])
    have pa : a.pc=39 := by simp [a,BProc,bb37,OracleBlocks.Op.eval,zero,cursor,pc]
    let t := BProc m f a bb39
    have st : MachinePath w m f a t 1 := path39 pa (by trivial)
    refine ⟨t,3,pathTrans sa st,?_,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
    simp [show ¬k<z by omega,show t.pc=46 from rfl,show t.mem 15=z from count]
  | @cons l r xs hlt hr endpoint tail ih =>
    let a := BProc m f s bb37
    have sa : MachinePath w m f s a 2 := path37 pc (by simp [AllValid,bb37,OracleBlocks.Op.Valid,Visible,zero,cursor];omega)
    have pa : a.pc=40 := by simp [a,BProc,bb37,OracleBlocks.Op.eval,zero,cursor]
    let b := BProc m f a bb40
    have sb : MachinePath w m f a b 3 := path40 pa (by
      simp [AllValid,bb40,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,a,BProc,bb37,Visible,one,count,budget] <;> omega)
    have cb : b.mem 15=z+1 := by simp [b,BProc,bb40,a,bb37,OracleBlocks.Op.eval,NState.put,count,one]
    have fb (i : ℕ) (hi : i≠15) : b.mem i=s.mem i := by simp [b,BProc,bb40,a,bb37,OracleBlocks.Op.eval,NState.put,Function.update_of_ne,hi]
    have pb : b.pc=if k < z+1 then 163 else 43 := by
      simp [b,BProc,bb40,OracleBlocks.Op.eval,NState.put,one,count,budget,a,bb37,zero,cursor]
    by_cases stop : k < z+1
    · have h : k < z+((l,r)::xs).length := by simp; omega
      refine ⟨b,5,pathTrans sa sb,?_,rfl,rfl,rfl,fun i hi _ _ => fb i hi⟩
      simp [h,stop,pb,cb,show k=z by omega]
    · have here : b.pc=43 := by simpa [stop] using pb
      let c := BProc m f b bb43
      have cur : b.mem 24=l+1 := (fb _ (by decide)).trans cursor
      have base : b.mem 18=N := (fb _ (by decide)).trans nptr
      have addr : 32 ≤ N+(l+1) := by omega
      have ne : N+(l+1)≠25 := by omega
      have atAddr : b.mem (N+(l+1))=M (N+(l+1)) := (fb _ (by omega)).trans (heap _ addr)
      have sc : MachinePath w m f b c 3 := path43 here (by
        simp [AllValid,bb43,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,Visible,cur,base] <;> omega)
      have fc (i : ℕ) (h15 : i≠15) (h24 : i≠24) (h25 : i≠25) : c.mem i=s.mem i := by
        simpa [c,BProc,bb43,OracleBlocks.Op.eval,NState.put,Function.update_of_ne,h24,h25] using fb i h15
      have cc : c.mem 24=M (N+(l+1)) := by simp [c,BProc,bb43,OracleBlocks.Op.eval,NState.put,cur,base,Function.update_of_ne ne,atAddr]
      have cz : c.mem 15=z+1 := by simpa [c,BProc,bb43,OracleBlocks.Op.eval,NState.put] using cb
      obtain ⟨t,T,pt,res,ot,it,ct,ft⟩ := ih c (z+1) (by omega) rfl
        ((fc 0 (by decide) (by decide) (by decide)).trans zero)
        ((fc 1 (by decide) (by decide) (by decide)).trans one)
        ((fc 9 (by decide) (by decide) (by decide)).trans budget) cc cz
        ((fc 18 (by decide) (by decide) (by decide)).trans nptr)
        (fun i hi => (fc i (by omega) (by omega) (by omega)).trans (heap i hi))
      refine ⟨t,8+T,pathTrans (pathTrans (pathTrans sa sb) sc) pt,?_,ot,it,ct,
        fun i h1 h2 h3 => (ft i h1 h2 h3).trans (fc i h1 h2 h3)⟩
      simp only [List.length_cons]
      split_ifs at res ⊢ <;> omega
theorem beginLevel {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (v : ℕ)
    (pc : s.pc=30) (layout : BucketLayout k m lam s) (value : s.mem 12=v)
    (validW : v ≤ lam) (cap : 40+lam+4*m < 2^(w-1)) (F : ℕ → List (ℕ × ℕ))
    (buckets : BucketState m lam s (v+1) F) :
    ∃ a : NState, MachinePath w m f s a 7 ∧ a.pc=37 ∧ BucketLayout k m lam a ∧
      a.mem 12=v ∧ a.mem 16=s.mem 16 ∧ a.mem 14=0 ∧ a.mem 15=0 ∧ a.mem 24=a.mem 13 ∧
      ChainAt m lam a (a.mem 13) (F v) ∧ BucketState m lam a v F ∧
      a.output=s.output ∧ a.calls=s.calls ∧ a.input=s.input := by
  let a := BProc m f s bb30
  obtain ⟨z,one,k',m',lam',R,N,A,B⟩ := layout
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have addr : 32 ≤ 32+v := by omega
  have avoid : 32+v≠25 := by omega
  have valid : AllValid w m f s bb30 := by
    simp [AllValid,bb30,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,Visible,B,value] <;> omega
  have stepA : MachinePath w m f s a 7 := path30 pc valid
  have kept (i : ℕ) (hi : i≠13 ∧ i≠14 ∧ i≠15 ∧ i≠24 ∧ i≠25 ∧ i≠32+v) : a.mem i=s.mem i := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hi
    simp [a,BProc,bb30,OracleBlocks.Op.eval,NState.put,B,value,Function.update_of_ne,h1,h2,h3,h4,h5,h6]
  have low (i : ℕ) (hi : i<32) (other : i≠13 ∧ i≠14 ∧ i≠15 ∧ i≠24 ∧ i≠25) : a.mem i=s.mem i :=
    kept i (by omega)
  have newlayout : BucketLayout k m lam a :=
    ⟨(low _ (by decide) (by decide)).trans z,(low _ (by decide) (by decide)).trans one,
      (low _ (by decide) (by decide)).trans k',(low _ (by decide) (by decide)).trans m',
      (low _ (by decide) (by decide)).trans lam',(low _ (by decide) (by decide)).trans R,
      (low _ (by decide) (by decide)).trans N,(low _ (by decide) (by decide)).trans A,
      (low _ (by decide) (by decide)).trans B⟩
  have chain (p : ℕ) (L : List (ℕ × ℕ)) (hc : ChainAt m lam s p L) : ChainAt m lam a p L := by
    apply chainCongr hc
    intro i hi
    constructor <;> apply kept <;> dsimp only [rightBase,nextBase] <;> omega
  have head : a.mem 13=s.mem (32+v) := by
    simp [a,BProc,bb30,OracleBlocks.Op.eval,NState.put,B,value,
      Function.update_of_ne,avoid,show 13≠32+v by omega]
  have zero : a.mem 14=0 ∧ a.mem 15=0 ∧ a.mem 24=a.mem 13 := by
    simp [a,BProc,bb30,OracleBlocks.Op.eval,NState.put,B,value,Function.update_of_ne,
      avoid,z,show 0≠32+v by omega,show 13≠32+v by omega]
  refine ⟨a,stepA,by change s.pc+1+1+1+1+1+1+1=37; rw [pc],newlayout,
    (low 12 (by decide) (by decide)).trans value,low 16 (by decide) (by decide),
    zero.1,zero.2.1,zero.2.2,head ▸ chain _ _ (buckets v (by omega)),?_,rfl,rfl,rfl⟩
  intro j hj
  rw [kept (32+j) (by omega)]
  exact chain _ _ (buckets j (by omega))
theorem takeTop {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState)
    (layout : BucketLayout k m lam s) (cap : 40+2*lam+4*m < 2^(w-1)) (l r : ℕ)
    (hl : l < r) (hr : r ≤ m) (pc : s.pc=51) (head : s.mem 13=l+1)
    (highest : s.mem 12=f l r) (right : s.mem (rightBase lam+(l+1))=r) :
    ∃ t, MachinePath w m f s t 9 ∧ t.pc=60 ∧
      t.mem 24=l+1 ∧ t.mem 13=s.mem (nextBase lam m+(l+1)) ∧ t.mem 21=r ∧
      t.mem 2=l ∧ t.mem 3=l+1 ∧ t.mem 4=r ∧ t.mem 5=f l r ∧ t.output=s.output ∧
      t.input=s.input ∧ t.calls=s.calls ∧
      ∀ i, i≠2 → i≠3 → i≠4 → i≠5 → i≠13 → i≠21 → i≠24 → i≠25 → t.mem i=s.mem i := by
  obtain ⟨z,o,_,_,_,R,N,_,_⟩ := layout
  let t := BProc m f s bb51
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have byR : 32 ≤ rightBase lam+(l+1) := by dsimp [rightBase];omega
  have byN : 32 ≤ nextBase lam m+(l+1) := by dsimp [nextBase,rightBase];omega
  have rn : rightBase lam+(l+1)≠25 ∧ rightBase lam+(l+1)≠24 ∧ rightBase lam+(l+1)≠13 ∧ rightBase lam+(l+1)≠2 := by omega
  have nn : nextBase lam m+(l+1)≠25 ∧ nextBase lam m+(l+1)≠24 := by omega
  have ok : AllValid w m f s bb51 := by
    simp [AllValid,bb51,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,Visible,R,N,z,o,head] <;>
      dsimp only [rightBase,nextBase] at * <;> omega
  refine ⟨t,path51 pc ok,by change s.pc+1+1+1+1+1+1+1+1+1=60;rw [pc],?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try (simp [t,BProc,bb51,OracleBlocks.Op.eval,NState.put,head,z,o,R,N,highest,
    Function.update_of_ne,rn.1,rn.2.1,rn.2.2.1,rn.2.2.2,nn.1,nn.2,right])
  intro i h2 h3 h4 h5 h13 h21 h24 h25
  simp [Function.update_of_ne,h2,h3,h4,h5,h13,h21,h24,h25]

theorem branches {w m : ℕ} {f : ℕ → ℕ → ℕ} (s : NState) (x y dest : ℕ)
    (code : balancedOracleProgram[s.pc]?=some (.sub 29 x y))
    (code2 : balancedOracleProgram[s.pc+1]?=some (.bltz 29 dest))
    (vx : Visible x) (vy : Visible y) (cx : s.mem x < 2^(w-1)) (cy : s.mem y < 2^(w-1)) :
    MachinePath w m f s {s with pc:=if s.mem x < s.mem y then dest else s.pc+2} 2 := by
  intro ω a enc
  apply block_step balancedOracleProgram ω m f s a (.ltJump x y dest) _ enc ⟨vx,vy,cx,cy⟩
  intro j hj
  change j<2 at hj
  interval_cases j
  · exact code
  · exact code2

theorem jumps {w m : ℕ} {f : ℕ → ℕ → ℕ} (s : NState) (dest : ℕ)
    (code : balancedOracleProgram[s.pc]?=some (.jmp dest)) : MachinePath w m f s {s with pc:=dest} 1 := by
  intro ω a enc
  apply block_step balancedOracleProgram ω m f s a (.jump dest) _ enc trivial
  intro i hi
  change i<1 at hi
  interval_cases i; exact code
theorem splitDecision {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (l r p : ℕ) (lg : l < p) (pg : p ≤ r) (rg : r ≤ m) (pc : s.pc=75)
    (one : s.mem 1=1) (peak : s.mem 12=f l r) (pivotReg : s.mem 3=p) (endReg : s.mem 21=r)
    (trace : QueryTrace m s) (cap : 40+2*lam+4*m < 2^(w-1)) :
    ∃ t n, MachinePath w m f s t n ∧ n ≤ 8 ∧
      t.pc=(if p < r ∧ f p r=f l r then 84 else 100) ∧ QueryTrace m t ∧
      ∀ i, i≠22 → t.mem i=s.mem i := by
  let a := BProc m f s bb75
  have stepA : MachinePath w m f s a 2 := path75 pc (by simp [AllValid,bb75,OracleBlocks.Op.Valid,
    Visible,pivotReg,endReg] <;> omega)
  have apc : a.pc=if p < r then 78 else 77 := by simp [a,BProc,bb75,OracleBlocks.Op.eval,pivotReg,endReg,pc]
  by_cases pr : p < r
  · have here : a.pc=78 := by simpa [pr] using apc
    let t := BProc m f a bb78
    obtain ⟨eqI,Qs,out,cnt,hqs⟩ := trace
    have qreply : oracleReply m f (s.output++[1,p,r])=f p r := by simp [oracleReply,pr,rg]
    have bw : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
    have wpos : 0 < w := by
      by_contra! h
      have hz : w=0 := by omega
      subst w
      norm_num at cap
    have v1 := H.2.2.2.2.1 l r (by omega) rg
    have v2 := H.2.2.2.2.1 p r pr rg
    have cmp := H.2.2.2.1 p r l r lg.le pr le_rfl rg
    have stepT : MachinePath w m f a t 6 := path78 here (by
      simp [AllValid,bb78,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,a,BProc,bb75,Visible,eqI,
        pivotReg,endReg,one,peak,List.append_assoc,qreply] <;> omega)
    refine ⟨t,8,pathTrans stepA stepT,by decide,?_,?_,?_⟩
    · simp [t,a,BProc,bb78,bb75,OracleBlocks.Op.eval,NState.put,one,pivotReg,endReg,eqI,List.append_assoc,qreply,peak,pr]
      split_ifs <;> omega
    · refine ⟨by simp [t,BProc,bb78,a,bb75,OracleBlocks.Op.eval,NState.put,eqI],Qs++[(p,r)],?_,?_,?_⟩
      · simp [t,BProc,bb78,a,bb75,OracleBlocks.Op.eval,NState.put,eqI,one,pivotReg,endReg,out,List.append_assoc]
      · simp [t,BProc,bb78,a,bb75,OracleBlocks.Op.eval,NState.put,eqI,cnt]
      · intro q hq
        rcases List.mem_append.mp hq with prior | more
        · exact hqs q prior
        · obtain rfl := List.mem_singleton.mp more
          exact ⟨pr,rg⟩
    · intro i hi
      simp [t,BProc,bb78,a,bb75,OracleBlocks.Op.eval,NState.put,eqI,Function.update_of_ne,hi]
  · have here : a.pc=77 := by simpa [pr] using apc
    let t := BProc m f a bb77
    have stepT : MachinePath w m f a t 1 := path77 here (by trivial)
    exact ⟨t,3,pathTrans stepA stepT,by decide,by simp [pr,t,BProc,bb77,OracleBlocks.Op.eval],trace,fun _ _ => rfl⟩
def PivotActual {w : ℕ} (f : ℕ → ℕ → ℕ) (m : ℕ) (s : NState)
    (Post : ℕ → NState → Prop) : Prop :=
  ∀ (ω : ℕ → BitVec w) (a : Config w × ℕ), Encodes a s → ∃ n t,
    Encodes ((oStep balancedOracleProgram ω m f)^[n] a) t ∧
    ((oStep balancedOracleProgram ω m f)^[n] a).1.coinPos=a.1.coinPos ∧ Post n t

theorem currentPivot {w k m lam : ℕ} {f : ℕ → ℕ → ℕ} (s : NState)
    (H : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1)) (l r : ℕ) (hl : l < r) (hr : r ≤ m)
    (pc : s.pc=60) (inp : QueryTrace m s) (zero : s.mem 0=0) (one : s.mem 1=1)
    (reg2 : s.mem 2=l) (reg3 : s.mem 3=l+1) (reg4 : s.mem 4=r) (reg5 : s.mem 5=f l r) :
    PivotActual (w:=w) f m s (fun n t => n ≤ 12*Nat.clog 2 m+3 ∧ t.pc=75 ∧
      t.mem 3=pivot m f (l,r) ∧ t.mem 4=pivot m f (l,r) ∧
      (∀ i, i≠3 → i≠4 → t.mem i=s.mem i) ∧ QueryTrace m t) := by
  intro ω a enc
  obtain ⟨pcA,iA,oA,cA,mem⟩ := enc
  have inline : ∀ i < 15, balancedOracleProgram[60+i]?=(pivotCode 60 75)[i]? := by
    intro i hi; interval_cases i <;> rfl
  have cap' : ∀ j, l < j → j ≤ m → 2*m+f l r+f l j+3 < 2^(w-1) := by
    intro j lj jm
    have := H.2.2.2.2.1 l j lj jm
    have := H.2.2.2.2.1 l r hl hr
    omega
  obtain ⟨j,qs,lo,hi,hv,least,nq,probes,pc',i',cnt',out',coin,h0,h1,h2,h3,h4,h5,large⟩ :=
    oracle_binary_pivot balancedOracleProgram ω m f 60 75 inline a.1 a.2 l (l+1) r (f l r) (pcA.trans pc)
      (iA.trans inp.1) (by rw [mem 0 (by unfold Visible; decide),zero];rfl)
      (by rw [mem 1 (by unfold Visible; decide),one];rfl) (by rw [mem 2 (by unfold Visible; decide),reg2])
      (by rw [mem 3 (by unfold Visible; decide),reg3]) (by rw [mem 4 (by unfold Visible; decide),reg4])
      (by rw [mem 5 (by unfold Visible; decide),reg5]) (by omega) hl hr le_rfl H.2.2.2.1 cap'
  obtain ⟨L,R,hit,minimal⟩ := pivot_spec H (l,r) ⟨hl,hr⟩
  change l < pivot m f (l,r) at L
  change f l (pivot m f (l,r))=f l r at hit
  have idj : j=pivot m f (l,r) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hsmall := minimal j (by omega) h
      change f l j < f l r at hsmall
      omega
    · have hsmall := least (pivot m f (l,r)) (by omega) h
      omega
  let t : NState := ⟨75,Function.update (Function.update s.mem 3 j) 4 j,[],
    s.output++qs.flatMap (fun x => [1,l,x]),s.calls+qs.length⟩
  have frame (i : ℕ) (n3 : i≠3) (n4 : i≠4) : t.mem i=s.mem i := by
    simp [t,Function.update_of_ne,n3,n4]
  refine ⟨12*qs.length+3,t,⟨pc',i',out'.trans (by rw [oA]),cnt'.trans (by rw [cA]),?_⟩,coin,?_,rfl,?_,?_,frame,?_⟩
  · intro i vi
    by_cases h : i=3
    · subst i; simpa [t] using h3
    by_cases g : i=4
    · subst i; simpa [t] using h4
    rw [frame i h g]
    have unchanged : ((oStep balancedOracleProgram ω m f)^[12*qs.length+3] a).1.mem i=a.1.mem i := by
      by_cases small : i<9
      · rcases vi with ⟨v6,v7,v8,_⟩
        interval_cases i <;> first | assumption | contradiction
      · exact large i (by omega)
    exact unchanged.trans (mem i vi)
  · have := Nat.clog_mono_right 2 (show r+1-(l+1) ≤ m by omega)
    omega
  · simpa [t] using idj
  · simpa [t] using idj
  · obtain ⟨_,Q,out,cnt,valid⟩ := inp
    refine ⟨rfl,Q++qs.map (fun x => (l,x)),?_,?_,?_⟩
    · simp [t,out,List.flatMap_map,Function.comp_def]
    · simp [t,cnt]
    · intro q hq
      rcases List.mem_append.mp hq with prior | more
      · exact valid q prior
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp more
      have := probes x hx
      exact ⟨by omega,by omega⟩

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false

def HoldsPivots (m lam : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) (held : List Seg) : Prop :=
  ∀ i ∈ held, s.mem (pivotBase lam m+(i.1+1))=pivot m f i

structure Stacks (m lam : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) (v : ℕ)
    (todo held : List Seg) (B : Bins) : Prop where
  todoChain : ChainAt m lam s (s.mem 13) todo
  heldChain : ChainAt m lam s (s.mem 14) held
  pivots : HoldsPivots m lam f s held
  buckets : BucketState m lam s v B

structure MachineRep (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) (c : Cursor) : Prop where
  layout : BucketLayout k m lam s
  trace : QueryTrace m s
  value : s.mem 12=c.view.v
  total : s.mem 16=c.view.entries.length
  specific : match c with
    | .level v B => s.pc=30 ∧ BucketState m lam s (v+1) B
    | .grow v T H B => s.pc=46 ∧ s.mem 15=T.length+H.length ∧ Stacks m lam f s v T H B
    | .lower v H B => s.pc=106 ∧ Stacks m lam f s v [] H B
    | .report v T H B => s.pc=163 ∧ Stacks m lam f s v T H B

def costUnit (m : ℕ) := 120 + 12*Nat.clog 2 m

theorem chainSmall {M R N m p L} (c : BucketChain M R N m p L) : p ≤ m := by
  cases c <;> omega

theorem viewCount {m lam : ℕ} {f : ℕ → ℕ → ℕ} {V : View} (g : Good m lam f V) :
    V.entries.length ≤ m := by
  have cov := g.part.2.length_eq
  have bound (T : List Seg) (h : ∀ i∈T, i.1 < i.2) : T.length ≤ (cover T).length := by
    induction T with
    | nil => rfl
    | cons a t ih =>
      have x := h a (by simp)
      have := ih (fun i hi => h i (by simp [hi]))
      change t.length+1 ≤ (cells a++cover t).length
      simp only [List.length_append,cells,List.length_range'];omega
  have X := bound V.entries (fun i hi => (g.part.1 i hi).1)
  change (cover V.entries).length=(List.range m).length at cov
  rw [List.length_range] at cov
  omega

theorem stackCongr {m lam v : ℕ} {f : ℕ → ℕ → ℕ} {T H : List Seg} {B : Bins} {s t : NState}
    (st : Stacks m lam f s v T H B) (large : ∀ i, 32 ≤ i → t.mem i=s.mem i)
    (active : t.mem 13=s.mem 13) (held : t.mem 14=s.mem 14) : Stacks m lam f t v T H B := by
  have tr {p L} (h : ChainAt m lam s p L) : ChainAt m lam t p L :=
    chainCongr h (fun i _ => ⟨large _ (by simp [rightBase];omega),large _ (by simp [nextBase,rightBase];omega)⟩)
  refine ⟨active ▸ tr st.todoChain,held ▸ tr st.heldChain,?_,?_⟩
  · intro i hi
    rw [large _ (by simp [pivotBase,nextBase,rightBase];omega)]
    exact st.pivots i hi
  · intro j hj
    rw [large _ (by omega)]
    exact tr (st.buckets j hj)

theorem layoutCongr {k m lam : ℕ} {s t : NState} (lay : BucketLayout k m lam s)
    (h : ∀ i, i ∈ ([0,1,9,10,11,17,18,19,20] : List ℕ) → t.mem i=s.mem i) : BucketLayout k m lam t := by
  obtain ⟨a,b,c,d,e,g,i,j,l⟩ := lay
  exact ⟨(h 0 (by decide)).trans a,(h 1 (by decide)).trans b,(h 9 (by decide)).trans c,
    (h 10 (by decide)).trans d,(h 11 (by decide)).trans e,(h 17 (by decide)).trans g,
    (h 18 (by decide)).trans i,(h 19 (by decide)).trans j,(h 20 (by decide)).trans l⟩

theorem queryCongr {m : ℕ} {s t : NState} (q : QueryTrace m s) (out : t.output=s.output)
    (inp : t.input=s.input) (count : t.calls=s.calls) : QueryTrace m t := by
  obtain ⟨x,Q,a,b,c⟩ := q
  exact ⟨inp.trans x,Q,out.trans a,count.trans b,c⟩

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false

theorem memberCell {a b x : ℕ} (h1 : a ≤ x) (h2 : x < b) : x ∈ cells (a,b) := by
  apply List.mem_range'.mpr
  exact ⟨x-a,by omega,by simp;omega⟩

theorem outside {m : ℕ} {I : Seg} {rest : List Seg} (part : IsIntervalPartition m (I::rest))
    (J : Seg) (hj : J∈rest) {x : ℕ} (lo : I.1 ≤ x) (hi : x < I.2) : J.1 ≠ x := by
  intro eq
  have nodup := part.2.nodup_iff.mpr (List.nodup_range)
  change (cells I++cover rest).Nodup at nodup
  have ne := (List.nodup_append.mp nodup).2.2
  have jvalid := part.1 J (List.mem_cons_of_mem _ hj)
  have xc : x ∈ cells I := memberCell lo hi
  have yc : J.1 ∈ cover rest :=
    List.mem_flatMap.mpr ⟨J,hj,memberCell le_rfl jvalid.1⟩
  exact ne _ xc _ yc eq.symm

theorem bucketInLower {v j : ℕ} {B : Bins} (h : j < v) {I : Seg} (mem : I∈B j) : I∈descendingBuckets B v := by
  induction v with
  | zero => omega
  | succ v ih =>
    change I∈B v ++ descendingBuckets B v
    by_cases eq : j=v
    · exact List.mem_append_left _ (eq ▸ mem)
    · exact List.mem_append_right _ (ih (by omega))

theorem chainFields {M R N m p L} (c : BucketChain M R N m p L) {i : Seg} (hi : i∈L) :
    i.1 < i.2 ∧ i.2 ≤ m := by
  induction c with
  | nil => cases hi
  | cons h1 h2 er tail ih =>
    rcases List.mem_cons.mp hi with rfl | inTail
    · exact ⟨h1,h2⟩
    · exact ih inTail

theorem chainRight {M R N m p L} (c : BucketChain M R N m p L) {i : Seg} (hi : i∈L) :
    M (R+(i.1+1))=i.2 := by
  induction c with
  | nil => cases hi
  | cons h1 h2 er tail ih =>
    rcases List.mem_cons.mp hi with rfl | inTail
    · exact er
    · exact ih inTail

theorem lowerPart {v m lam : ℕ} {f : ℕ → ℕ → ℕ} {I : Seg} {H : List Seg} {B : Bins}
    (good : Good m lam f (Cursor.lower v (I::H) B).view) :
    IsIntervalPartition m (I::(H++descendingBuckets B v)) := good.part

theorem growPart {v m lam : ℕ} {f : ℕ → ℕ → ℕ} {I : Seg} {T H : List Seg} {B : Bins}
    (good : Good m lam f (Cursor.grow v (I::T) H B).view) :
    IsIntervalPartition m (I::((T++H)++descendingBuckets B v)) := good.part

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000 in
theorem startBuckets {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f)
    (cap : 40+lam+4*m < 2^(w-1)) :
    let v := f 0 m
    let F : ℕ → List (ℕ × ℕ) := fun j => if j=v then [(0,m)] else []
    ∃ a : NState, MachinePath w m f (initNat k m lam) a 30 ∧ a.pc=30 ∧ a.mem 12=v ∧
      a.mem 16=1 ∧ BucketLayout k m lam a ∧ QueryTrace m a ∧ BucketState m lam a (v+1) F := by
  let v := f 0 m
  have mpos : 0 < m := lt_trans H.1 H.2.1
  have hweight : v ≤ lam := H.2.2.2.2.1 0 m mpos le_rfl
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have reply : oracleReply m f [1,0,m]=v := by simp [oracleReply,mpos,v]
  have wpos : 0 < w := by
    by_contra! h
    have hz : w=0 := by omega
    subst w
    norm_num at cap
  let u0 : ℕ → ℕ := fun _ => 0
  let t0 := initNat k m lam
  let u1 := Function.update u0 (9) (k)
  let t1 : NState := ⟨1,u1,[m,lam],[],0⟩
  have v0 : (OracleBlocks.Op.read 9).Valid w t0 := by
    simp [OracleBlocks.Op.Valid,t0,initNat,Visible,rightBase,nextBase,pivotBase] <;> omega
  have eval0 : (OracleBlocks.Op.read 9).eval m f t0=t1 := by
    simp only [OracleBlocks.Op.eval,NState.put,t0,t1,initNat,u1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st0 : MachinePath w m f t0 t1 1 := by
    rw [←eval0]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t0 a (OracleBlocks.Op.read 9) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v0
  let u2 := Function.update u1 (10) (m)
  let t2 : NState := ⟨2,u2,[lam],[],0⟩
  have v1 : (OracleBlocks.Op.read 10).Valid w t1 := by
    simp [OracleBlocks.Op.Valid,t1,initNat,Visible,rightBase,nextBase,pivotBase] <;> omega
  have eval1 : (OracleBlocks.Op.read 10).eval m f t1=t2 := by
    simp only [OracleBlocks.Op.eval,NState.put,t1,t2,initNat,u2,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st1 : MachinePath w m f t1 t2 1 := by
    rw [←eval1]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t1 a (OracleBlocks.Op.read 10) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v1
  let u3 := Function.update u2 (11) (lam)
  let t3 : NState := ⟨3,u3,[],[],0⟩
  have v2 : (OracleBlocks.Op.read 11).Valid w t2 := by
    simp [OracleBlocks.Op.Valid,t2,initNat,Visible,rightBase,nextBase,pivotBase] <;> omega
  have eval2 : (OracleBlocks.Op.read 11).eval m f t2=t3 := by
    simp only [OracleBlocks.Op.eval,NState.put,t2,t3,initNat,u3,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st2 : MachinePath w m f t2 t3 1 := by
    rw [←eval2]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t2 a (OracleBlocks.Op.read 11) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v2
  let u4 := Function.update u3 (1) (1)
  let t4 : NState := ⟨4,u4,[],[],0⟩
  have v3 : (OracleBlocks.Op.one 1).Valid w t3 := by
    simp [OracleBlocks.Op.Valid,t3,initNat,Visible,rightBase,nextBase,pivotBase] <;> omega
  have eval3 : (OracleBlocks.Op.one 1).eval m f t3=t4 := by
    simp only [OracleBlocks.Op.eval,NState.put,t3,t4,initNat,u4,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st3 : MachinePath w m f t3 t4 1 := by
    rw [←eval3]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t3 a (OracleBlocks.Op.one 1) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v3
  let u5 := Function.update u4 (20) (1)
  let t5 : NState := ⟨5,u5,[],[],0⟩
  have v4 : (OracleBlocks.Op.one 20).Valid w t4 := by
    simp [OracleBlocks.Op.Valid,t4,initNat,Visible,rightBase,nextBase,pivotBase] <;> omega
  have eval4 : (OracleBlocks.Op.one 20).eval m f t4=t5 := by
    simp only [OracleBlocks.Op.eval,NState.put,t4,t5,initNat,u5,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st4 : MachinePath w m f t4 t5 1 := by
    rw [←eval4]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t4 a (OracleBlocks.Op.one 20) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v4
  have m5_0 : u5 (20)=1 := by
    apply Function.update_self
  let u6 := Function.update u5 (20) (2)
  let t6 : NState := ⟨6,u6,[],[],0⟩
  have v5 : (OracleBlocks.Op.add 20 20 20).Valid w t5 := by
    simp [OracleBlocks.Op.Valid,t5,initNat,Visible,m5_0,rightBase,nextBase,pivotBase] <;> omega
  have eval5 : (OracleBlocks.Op.add 20 20 20).eval m f t5=t6 := by
    simp only [OracleBlocks.Op.eval,NState.put,t5,t6,initNat,u6,m5_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st5 : MachinePath w m f t5 t6 1 := by
    rw [←eval5]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t5 a (OracleBlocks.Op.add 20 20 20) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v5
  have m6_0 : u6 (20)=2 := by
    apply Function.update_self
  let u7 := Function.update u6 (20) (4)
  let t7 : NState := ⟨7,u7,[],[],0⟩
  have v6 : (OracleBlocks.Op.add 20 20 20).Valid w t6 := by
    simp [OracleBlocks.Op.Valid,t6,initNat,Visible,m6_0,rightBase,nextBase,pivotBase] <;> omega
  have eval6 : (OracleBlocks.Op.add 20 20 20).eval m f t6=t7 := by
    simp only [OracleBlocks.Op.eval,NState.put,t6,t7,initNat,u7,m6_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st6 : MachinePath w m f t6 t7 1 := by
    rw [←eval6]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t6 a (OracleBlocks.Op.add 20 20 20) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v6
  have m7_0 : u7 (20)=4 := by
    apply Function.update_self
  let u8 := Function.update u7 (20) (8)
  let t8 : NState := ⟨8,u8,[],[],0⟩
  have v7 : (OracleBlocks.Op.add 20 20 20).Valid w t7 := by
    simp [OracleBlocks.Op.Valid,t7,initNat,Visible,m7_0,rightBase,nextBase,pivotBase] <;> omega
  have eval7 : (OracleBlocks.Op.add 20 20 20).eval m f t7=t8 := by
    simp only [OracleBlocks.Op.eval,NState.put,t7,t8,initNat,u8,m7_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st7 : MachinePath w m f t7 t8 1 := by
    rw [←eval7]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t7 a (OracleBlocks.Op.add 20 20 20) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v7
  have m8_0 : u8 (20)=8 := by
    apply Function.update_self
  let u9 := Function.update u8 (20) (16)
  let t9 : NState := ⟨9,u9,[],[],0⟩
  have v8 : (OracleBlocks.Op.add 20 20 20).Valid w t8 := by
    simp [OracleBlocks.Op.Valid,t8,initNat,Visible,m8_0,rightBase,nextBase,pivotBase] <;> omega
  have eval8 : (OracleBlocks.Op.add 20 20 20).eval m f t8=t9 := by
    simp only [OracleBlocks.Op.eval,NState.put,t8,t9,initNat,u9,m8_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st8 : MachinePath w m f t8 t9 1 := by
    rw [←eval8]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t8 a (OracleBlocks.Op.add 20 20 20) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v8
  have m9_0 : u9 (20)=16 := by
    apply Function.update_self
  let u10 := Function.update u9 (20) (32)
  let t10 : NState := ⟨10,u10,[],[],0⟩
  have v9 : (OracleBlocks.Op.add 20 20 20).Valid w t9 := by
    simp [OracleBlocks.Op.Valid,t9,initNat,Visible,m9_0,rightBase,nextBase,pivotBase] <;> omega
  have eval9 : (OracleBlocks.Op.add 20 20 20).eval m f t9=t10 := by
    simp only [OracleBlocks.Op.eval,NState.put,t9,t10,initNat,u10,m9_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st9 : MachinePath w m f t9 t10 1 := by
    rw [←eval9]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t9 a (OracleBlocks.Op.add 20 20 20) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v9
  have m10_0 : u10 (20)=32 := by
    apply Function.update_self
  have m10_1 : u10 (11)=lam := by
    rw [show u10 (11) = u9 (11) from Function.update_of_ne (show (11)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (11) = u8 (11) from Function.update_of_ne (show (11)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (11) = u7 (11) from Function.update_of_ne (show (11)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (11) = u6 (11) from Function.update_of_ne (show (11)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (11) = u5 (11) from Function.update_of_ne (show (11)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (11) = u4 (11) from Function.update_of_ne (show (11)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (11) = u3 (11) from Function.update_of_ne (show (11)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u11 := Function.update u10 (17) (32+lam)
  let t11 : NState := ⟨11,u11,[],[],0⟩
  have v10 : (OracleBlocks.Op.add 17 20 11).Valid w t10 := by
    simp [OracleBlocks.Op.Valid,t10,initNat,Visible,m10_0,m10_1,rightBase,nextBase,pivotBase] <;> omega
  have eval10 : (OracleBlocks.Op.add 17 20 11).eval m f t10=t11 := by
    simp only [OracleBlocks.Op.eval,NState.put,t10,t11,initNat,u11,m10_0,m10_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st10 : MachinePath w m f t10 t11 1 := by
    rw [←eval10]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t10 a (OracleBlocks.Op.add 17 20 11) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v10
  have m11_0 : u11 (17)=32+lam := by
    apply Function.update_self
  have m11_1 : u11 (1)=1 := by
    rw [show u11 (1) = u10 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (1) = u9 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (1) = u8 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (1) = u7 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (1) = u6 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (1) = u5 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (1) = u4 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u12 := Function.update u11 (17) (rightBase lam)
  let t12 : NState := ⟨12,u12,[],[],0⟩
  have v11 : (OracleBlocks.Op.add 17 17 1).Valid w t11 := by
    simp [OracleBlocks.Op.Valid,t11,initNat,Visible,m11_0,m11_1,rightBase,nextBase,pivotBase] <;> omega
  have eval11 : (OracleBlocks.Op.add 17 17 1).eval m f t11=t12 := by
    simp only [OracleBlocks.Op.eval,NState.put,t11,t12,initNat,u12,m11_0,m11_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st11 : MachinePath w m f t11 t12 1 := by
    rw [←eval11]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t11 a (OracleBlocks.Op.add 17 17 1) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v11
  have m12_0 : u12 (17)=rightBase lam := by
    apply Function.update_self
  have m12_1 : u12 (10)=m := by
    rw [show u12 (10) = u11 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (10) = u10 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (10) = u9 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (10) = u8 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (10) = u7 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (10) = u6 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (10) = u5 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (10) = u4 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (10) = u3 (10) from Function.update_of_ne (show (10)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (10) = u2 (10) from Function.update_of_ne (show (10)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u13 := Function.update u12 (18) (rightBase lam+m)
  let t13 : NState := ⟨13,u13,[],[],0⟩
  have v12 : (OracleBlocks.Op.add 18 17 10).Valid w t12 := by
    simp [OracleBlocks.Op.Valid,t12,initNat,Visible,m12_0,m12_1,rightBase,nextBase,pivotBase] <;> omega
  have eval12 : (OracleBlocks.Op.add 18 17 10).eval m f t12=t13 := by
    simp only [OracleBlocks.Op.eval,NState.put,t12,t13,initNat,u13,m12_0,m12_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st12 : MachinePath w m f t12 t13 1 := by
    rw [←eval12]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t12 a (OracleBlocks.Op.add 18 17 10) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v12
  have m13_0 : u13 (18)=rightBase lam+m := by
    apply Function.update_self
  have m13_1 : u13 (1)=1 := by
    rw [show u13 (1) = u12 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (1) = u11 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (1) = u10 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (1) = u9 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (1) = u8 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (1) = u7 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (1) = u6 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (1) = u5 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (1) = u4 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u14 := Function.update u13 (18) (nextBase lam m)
  let t14 : NState := ⟨14,u14,[],[],0⟩
  have v13 : (OracleBlocks.Op.add 18 18 1).Valid w t13 := by
    simp [OracleBlocks.Op.Valid,t13,initNat,Visible,m13_0,m13_1,rightBase,nextBase,pivotBase] <;> omega
  have eval13 : (OracleBlocks.Op.add 18 18 1).eval m f t13=t14 := by
    simp only [OracleBlocks.Op.eval,NState.put,t13,t14,initNat,u14,m13_0,m13_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st13 : MachinePath w m f t13 t14 1 := by
    rw [←eval13]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t13 a (OracleBlocks.Op.add 18 18 1) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v13
  have m14_0 : u14 (18)=nextBase lam m := by
    apply Function.update_self
  have m14_1 : u14 (10)=m := by
    rw [show u14 (10) = u13 (10) from Function.update_of_ne (show (10)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (10) = u12 (10) from Function.update_of_ne (show (10)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (10) = u11 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (10) = u10 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (10) = u9 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (10) = u8 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (10) = u7 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (10) = u6 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (10) = u5 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (10) = u4 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (10) = u3 (10) from Function.update_of_ne (show (10)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (10) = u2 (10) from Function.update_of_ne (show (10)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u15 := Function.update u14 (19) (nextBase lam m+m)
  let t15 : NState := ⟨15,u15,[],[],0⟩
  have v14 : (OracleBlocks.Op.add 19 18 10).Valid w t14 := by
    simp [OracleBlocks.Op.Valid,t14,initNat,Visible,m14_0,m14_1,rightBase,nextBase,pivotBase] <;> omega
  have eval14 : (OracleBlocks.Op.add 19 18 10).eval m f t14=t15 := by
    simp only [OracleBlocks.Op.eval,NState.put,t14,t15,initNat,u15,m14_0,m14_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st14 : MachinePath w m f t14 t15 1 := by
    rw [←eval14]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t14 a (OracleBlocks.Op.add 19 18 10) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v14
  have m15_0 : u15 (19)=nextBase lam m+m := by
    apply Function.update_self
  have m15_1 : u15 (1)=1 := by
    rw [show u15 (1) = u14 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (1) = u13 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (1) = u12 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (1) = u11 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (1) = u10 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (1) = u9 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (1) = u8 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (1) = u7 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (1) = u6 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (1) = u5 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (1) = u4 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u16 := Function.update u15 (19) (pivotBase lam m)
  let t16 : NState := ⟨16,u16,[],[],0⟩
  have v15 : (OracleBlocks.Op.add 19 19 1).Valid w t15 := by
    simp [OracleBlocks.Op.Valid,t15,initNat,Visible,m15_0,m15_1,rightBase,nextBase,pivotBase] <;> omega
  have eval15 : (OracleBlocks.Op.add 19 19 1).eval m f t15=t16 := by
    simp only [OracleBlocks.Op.eval,NState.put,t15,t16,initNat,u16,m15_0,m15_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st15 : MachinePath w m f t15 t16 1 := by
    rw [←eval15]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t15 a (OracleBlocks.Op.add 19 19 1) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v15
  have m16_0 : u16 (1)=1 := by
    rw [show u16 (1) = u15 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (1) = u14 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (1) = u13 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (1) = u12 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (1) = u11 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (1) = u10 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (1) = u9 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (1) = u8 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (1) = u7 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (1) = u6 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (1) = u5 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (1) = u4 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let t17 : NState := ⟨17,u16,[],[1],0⟩
  have v16 : (OracleBlocks.Op.write 1).Valid w t16 := by
    simp [OracleBlocks.Op.Valid,t16,initNat,Visible,m16_0,rightBase,nextBase,pivotBase] <;> omega
  have eval16 : (OracleBlocks.Op.write 1).eval m f t16=t17 := by
    simp only [OracleBlocks.Op.eval,NState.put,t16,t17,initNat,m16_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st16 : MachinePath w m f t16 t17 1 := by
    rw [←eval16]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t16 a (OracleBlocks.Op.write 1) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v16
  have m17_0 : u16 (0)=0 := by
    rw [show u16 (0) = u15 (0) from Function.update_of_ne (show (0)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (0) = u14 (0) from Function.update_of_ne (show (0)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (0) = u13 (0) from Function.update_of_ne (show (0)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (0) = u12 (0) from Function.update_of_ne (show (0)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (0) = u11 (0) from Function.update_of_ne (show (0)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (0) = u10 (0) from Function.update_of_ne (show (0)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (0) = u9 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (0) = u8 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (0) = u7 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (0) = u6 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (0) = u5 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (0) = u4 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (0) = u3 (0) from Function.update_of_ne (show (0)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (0) = u2 (0) from Function.update_of_ne (show (0)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u2 (0) = u1 (0) from Function.update_of_ne (show (0)≠(10) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u1 (0) = u0 (0) from Function.update_of_ne (show (0)≠(9) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    all_goals rfl
  let t18 : NState := ⟨18,u16,[],[1,0],0⟩
  have v17 : (OracleBlocks.Op.write 0).Valid w t17 := by
    simp [OracleBlocks.Op.Valid,t17,initNat,Visible,m17_0,rightBase,nextBase,pivotBase] <;> omega
  have eval17 : (OracleBlocks.Op.write 0).eval m f t17=t18 := by
    simp only [OracleBlocks.Op.eval,NState.put,t17,t18,initNat,m17_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st17 : MachinePath w m f t17 t18 1 := by
    rw [←eval17]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t17 a (OracleBlocks.Op.write 0) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v17
  have m18_0 : u16 (10)=m := by
    rw [show u16 (10) = u15 (10) from Function.update_of_ne (show (10)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (10) = u14 (10) from Function.update_of_ne (show (10)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (10) = u13 (10) from Function.update_of_ne (show (10)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (10) = u12 (10) from Function.update_of_ne (show (10)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (10) = u11 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (10) = u10 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (10) = u9 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (10) = u8 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (10) = u7 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (10) = u6 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (10) = u5 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (10) = u4 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (10) = u3 (10) from Function.update_of_ne (show (10)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (10) = u2 (10) from Function.update_of_ne (show (10)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let t19 : NState := ⟨19,u16,[],[1,0,m],0⟩
  have v18 : (OracleBlocks.Op.write 10).Valid w t18 := by
    simp [OracleBlocks.Op.Valid,t18,initNat,Visible,m18_0,rightBase,nextBase,pivotBase] <;> omega
  have eval18 : (OracleBlocks.Op.write 10).eval m f t18=t19 := by
    simp only [OracleBlocks.Op.eval,NState.put,t18,t19,initNat,m18_0,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st18 : MachinePath w m f t18 t19 1 := by
    rw [←eval18]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t18 a (OracleBlocks.Op.write 10) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v18
  let u20 := Function.update u16 (12) (v)
  let t20 : NState := ⟨20,u20,[],[1,0,m],1⟩
  have v19 : (OracleBlocks.Op.read 12).Valid w t19 := by
    simp [OracleBlocks.Op.Valid,t19,initNat,Visible,rightBase,nextBase,pivotBase] <;> omega
  have eval19 : (OracleBlocks.Op.read 12).eval m f t19=t20 := by
    simp only [OracleBlocks.Op.eval,NState.put,t19,t20,initNat,u20,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st19 : MachinePath w m f t19 t20 1 := by
    rw [←eval19]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t19 a (OracleBlocks.Op.read 12) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v19
  have m20_0 : u20 (1)=1 := by
    rw [show u20 (1) = u16 (1) from Function.update_of_ne (show (1)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (1) = u15 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (1) = u14 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (1) = u13 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (1) = u12 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (1) = u11 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (1) = u10 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (1) = u9 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (1) = u8 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (1) = u7 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (1) = u6 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (1) = u5 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (1) = u4 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  have m20_1 : u20 (0)=0 := by
    rw [show u20 (0) = u16 (0) from Function.update_of_ne (show (0)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (0) = u15 (0) from Function.update_of_ne (show (0)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (0) = u14 (0) from Function.update_of_ne (show (0)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (0) = u13 (0) from Function.update_of_ne (show (0)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (0) = u12 (0) from Function.update_of_ne (show (0)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (0) = u11 (0) from Function.update_of_ne (show (0)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (0) = u10 (0) from Function.update_of_ne (show (0)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (0) = u9 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (0) = u8 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (0) = u7 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (0) = u6 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (0) = u5 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (0) = u4 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (0) = u3 (0) from Function.update_of_ne (show (0)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (0) = u2 (0) from Function.update_of_ne (show (0)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u2 (0) = u1 (0) from Function.update_of_ne (show (0)≠(10) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u1 (0) = u0 (0) from Function.update_of_ne (show (0)≠(9) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    all_goals rfl
  let u21 := Function.update u20 (16) (1)
  let t21 : NState := ⟨21,u21,[],[1,0,m],1⟩
  have v20 : (OracleBlocks.Op.add 16 1 0).Valid w t20 := by
    simp [OracleBlocks.Op.Valid,t20,initNat,Visible,m20_0,m20_1,rightBase,nextBase,pivotBase] <;> omega
  have eval20 : (OracleBlocks.Op.add 16 1 0).eval m f t20=t21 := by
    simp only [OracleBlocks.Op.eval,NState.put,t20,t21,initNat,u21,m20_0,m20_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st20 : MachinePath w m f t20 t21 1 := by
    rw [←eval20]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t20 a (OracleBlocks.Op.add 16 1 0) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v20
  have m21_0 : u21 (0)=0 := by
    rw [show u21 (0) = u20 (0) from Function.update_of_ne (show (0)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (0) = u16 (0) from Function.update_of_ne (show (0)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (0) = u15 (0) from Function.update_of_ne (show (0)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (0) = u14 (0) from Function.update_of_ne (show (0)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (0) = u13 (0) from Function.update_of_ne (show (0)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (0) = u12 (0) from Function.update_of_ne (show (0)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (0) = u11 (0) from Function.update_of_ne (show (0)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (0) = u10 (0) from Function.update_of_ne (show (0)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (0) = u9 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (0) = u8 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (0) = u7 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (0) = u6 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (0) = u5 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (0) = u4 (0) from Function.update_of_ne (show (0)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (0) = u3 (0) from Function.update_of_ne (show (0)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (0) = u2 (0) from Function.update_of_ne (show (0)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u2 (0) = u1 (0) from Function.update_of_ne (show (0)≠(10) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u1 (0) = u0 (0) from Function.update_of_ne (show (0)≠(9) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    all_goals rfl
  have m21_1 : u21 (1)=1 := by
    rw [show u21 (1) = u20 (1) from Function.update_of_ne (show (1)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (1) = u16 (1) from Function.update_of_ne (show (1)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (1) = u15 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (1) = u14 (1) from Function.update_of_ne (show (1)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (1) = u13 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (1) = u12 (1) from Function.update_of_ne (show (1)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (1) = u11 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (1) = u10 (1) from Function.update_of_ne (show (1)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (1) = u9 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (1) = u8 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (1) = u7 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (1) = u6 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (1) = u5 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (1) = u4 (1) from Function.update_of_ne (show (1)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u22 := Function.update u21 (26) (1)
  let t22 : NState := ⟨22,u22,[],[1,0,m],1⟩
  have v21 : (OracleBlocks.Op.add 26 0 1).Valid w t21 := by
    simp [OracleBlocks.Op.Valid,t21,initNat,Visible,m21_0,m21_1,rightBase,nextBase,pivotBase] <;> omega
  have eval21 : (OracleBlocks.Op.add 26 0 1).eval m f t21=t22 := by
    simp only [OracleBlocks.Op.eval,NState.put,t21,t22,initNat,u22,m21_0,m21_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st21 : MachinePath w m f t21 t22 1 := by
    rw [←eval21]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t21 a (OracleBlocks.Op.add 26 0 1) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v21
  have m22_0 : u22 (17)=rightBase lam := by
    rw [show u22 (17) = u21 (17) from Function.update_of_ne (show (17)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (17) = u20 (17) from Function.update_of_ne (show (17)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (17) = u16 (17) from Function.update_of_ne (show (17)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (17) = u15 (17) from Function.update_of_ne (show (17)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (17) = u14 (17) from Function.update_of_ne (show (17)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (17) = u13 (17) from Function.update_of_ne (show (17)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (17) = u12 (17) from Function.update_of_ne (show (17)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  have m22_1 : u22 (26)=1 := by
    apply Function.update_self
  let u23 := Function.update u22 (25) (rightBase lam+1)
  let t23 : NState := ⟨23,u23,[],[1,0,m],1⟩
  have v22 : (OracleBlocks.Op.add 25 17 26).Valid w t22 := by
    simp [OracleBlocks.Op.Valid,t22,initNat,Visible,m22_0,m22_1,rightBase,nextBase,pivotBase] <;> omega
  have eval22 : (OracleBlocks.Op.add 25 17 26).eval m f t22=t23 := by
    simp only [OracleBlocks.Op.eval,NState.put,t22,t23,initNat,u23,m22_0,m22_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st22 : MachinePath w m f t22 t23 1 := by
    rw [←eval22]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t22 a (OracleBlocks.Op.add 25 17 26) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v22
  have m23_0 : u23 (25)=rightBase lam+1 := by
    apply Function.update_self
  have m23_1 : u23 (10)=m := by
    rw [show u23 (10) = u22 (10) from Function.update_of_ne (show (10)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (10) = u21 (10) from Function.update_of_ne (show (10)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (10) = u20 (10) from Function.update_of_ne (show (10)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (10) = u16 (10) from Function.update_of_ne (show (10)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (10) = u15 (10) from Function.update_of_ne (show (10)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (10) = u14 (10) from Function.update_of_ne (show (10)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (10) = u13 (10) from Function.update_of_ne (show (10)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (10) = u12 (10) from Function.update_of_ne (show (10)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (10) = u11 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (10) = u10 (10) from Function.update_of_ne (show (10)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (10) = u9 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (10) = u8 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (10) = u7 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (10) = u6 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (10) = u5 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (10) = u4 (10) from Function.update_of_ne (show (10)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (10) = u3 (10) from Function.update_of_ne (show (10)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (10) = u2 (10) from Function.update_of_ne (show (10)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u24 := Function.update u23 (rightBase lam+1) (m)
  let t24 : NState := ⟨24,u24,[],[1,0,m],1⟩
  have v23 : (OracleBlocks.Op.store 25 10).Valid w t23 := by
    simp [OracleBlocks.Op.Valid,t23,initNat,Visible,m23_0,m23_1,rightBase,nextBase,pivotBase] <;> omega
  have eval23 : (OracleBlocks.Op.store 25 10).eval m f t23=t24 := by
    simp only [OracleBlocks.Op.eval,NState.put,t23,t24,initNat,u24,m23_0,m23_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st23 : MachinePath w m f t23 t24 1 := by
    rw [←eval23]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t23 a (OracleBlocks.Op.store 25 10) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v23
  have m24_0 : u24 (20)=32 := by
    rw [show u24 (20) = u23 (20) from Function.update_of_ne (show (20)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (20) = u22 (20) from Function.update_of_ne (show (20)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (20) = u21 (20) from Function.update_of_ne (show (20)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (20) = u20 (20) from Function.update_of_ne (show (20)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (20) = u16 (20) from Function.update_of_ne (show (20)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (20) = u15 (20) from Function.update_of_ne (show (20)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (20) = u14 (20) from Function.update_of_ne (show (20)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (20) = u13 (20) from Function.update_of_ne (show (20)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (20) = u12 (20) from Function.update_of_ne (show (20)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (20) = u11 (20) from Function.update_of_ne (show (20)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (20) = u10 (20) from Function.update_of_ne (show (20)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  have m24_1 : u24 (12)=v := by
    rw [show u24 (12) = u23 (12) from Function.update_of_ne (show (12)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (12) = u22 (12) from Function.update_of_ne (show (12)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (12) = u21 (12) from Function.update_of_ne (show (12)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (12) = u20 (12) from Function.update_of_ne (show (12)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u25 := Function.update u24 (25) (32+v)
  let t25 : NState := ⟨25,u25,[],[1,0,m],1⟩
  have v24 : (OracleBlocks.Op.add 25 20 12).Valid w t24 := by
    simp [OracleBlocks.Op.Valid,t24,initNat,Visible,m24_0,m24_1,rightBase,nextBase,pivotBase] <;> omega
  have eval24 : (OracleBlocks.Op.add 25 20 12).eval m f t24=t25 := by
    simp only [OracleBlocks.Op.eval,NState.put,t24,t25,initNat,u25,m24_0,m24_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st24 : MachinePath w m f t24 t25 1 := by
    rw [←eval24]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t24 a (OracleBlocks.Op.add 25 20 12) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v24
  have m25_0 : u25 (25)=32+v := by
    apply Function.update_self
  have m25_1 : u25 (32+v)=0 := by
    rw [show u25 (32+v) = u24 (32+v) from Function.update_of_ne (show (32+v)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u24 (32+v) = u23 (32+v) from Function.update_of_ne (show (32+v)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (32+v) = u22 (32+v) from Function.update_of_ne (show (32+v)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (32+v) = u21 (32+v) from Function.update_of_ne (show (32+v)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (32+v) = u20 (32+v) from Function.update_of_ne (show (32+v)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (32+v) = u16 (32+v) from Function.update_of_ne (show (32+v)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (32+v) = u15 (32+v) from Function.update_of_ne (show (32+v)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (32+v) = u14 (32+v) from Function.update_of_ne (show (32+v)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (32+v) = u13 (32+v) from Function.update_of_ne (show (32+v)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (32+v) = u12 (32+v) from Function.update_of_ne (show (32+v)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (32+v) = u11 (32+v) from Function.update_of_ne (show (32+v)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (32+v) = u10 (32+v) from Function.update_of_ne (show (32+v)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u10 (32+v) = u9 (32+v) from Function.update_of_ne (show (32+v)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u9 (32+v) = u8 (32+v) from Function.update_of_ne (show (32+v)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u8 (32+v) = u7 (32+v) from Function.update_of_ne (show (32+v)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u7 (32+v) = u6 (32+v) from Function.update_of_ne (show (32+v)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u6 (32+v) = u5 (32+v) from Function.update_of_ne (show (32+v)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u5 (32+v) = u4 (32+v) from Function.update_of_ne (show (32+v)≠(20) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u4 (32+v) = u3 (32+v) from Function.update_of_ne (show (32+v)≠(1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u3 (32+v) = u2 (32+v) from Function.update_of_ne (show (32+v)≠(11) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u2 (32+v) = u1 (32+v) from Function.update_of_ne (show (32+v)≠(10) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u1 (32+v) = u0 (32+v) from Function.update_of_ne (show (32+v)≠(9) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    all_goals rfl
  let u26 := Function.update u25 (27) (0)
  let t26 : NState := ⟨26,u26,[],[1,0,m],1⟩
  have v25 : (OracleBlocks.Op.load 27 25).Valid w t25 := by
    simp [OracleBlocks.Op.Valid,t25,initNat,Visible,m25_0,m25_1,rightBase,nextBase,pivotBase] <;> omega
  have eval25 : (OracleBlocks.Op.load 27 25).eval m f t25=t26 := by
    simp only [OracleBlocks.Op.eval,NState.put,t25,t26,initNat,u26,m25_0,m25_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st25 : MachinePath w m f t25 t26 1 := by
    rw [←eval25]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t25 a (OracleBlocks.Op.load 27 25) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v25
  have m26_0 : u26 (18)=nextBase lam m := by
    rw [show u26 (18) = u25 (18) from Function.update_of_ne (show (18)≠(27) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u25 (18) = u24 (18) from Function.update_of_ne (show (18)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u24 (18) = u23 (18) from Function.update_of_ne (show (18)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (18) = u22 (18) from Function.update_of_ne (show (18)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (18) = u21 (18) from Function.update_of_ne (show (18)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (18) = u20 (18) from Function.update_of_ne (show (18)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (18) = u16 (18) from Function.update_of_ne (show (18)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (18) = u15 (18) from Function.update_of_ne (show (18)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (18) = u14 (18) from Function.update_of_ne (show (18)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  have m26_1 : u26 (26)=1 := by
    rw [show u26 (26) = u25 (26) from Function.update_of_ne (show (26)≠(27) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u25 (26) = u24 (26) from Function.update_of_ne (show (26)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u24 (26) = u23 (26) from Function.update_of_ne (show (26)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (26) = u22 (26) from Function.update_of_ne (show (26)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u27 := Function.update u26 (25) (nextBase lam m+1)
  let t27 : NState := ⟨27,u27,[],[1,0,m],1⟩
  have v26 : (OracleBlocks.Op.add 25 18 26).Valid w t26 := by
    simp [OracleBlocks.Op.Valid,t26,initNat,Visible,m26_0,m26_1,rightBase,nextBase,pivotBase] <;> omega
  have eval26 : (OracleBlocks.Op.add 25 18 26).eval m f t26=t27 := by
    simp only [OracleBlocks.Op.eval,NState.put,t26,t27,initNat,u27,m26_0,m26_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st26 : MachinePath w m f t26 t27 1 := by
    rw [←eval26]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t26 a (OracleBlocks.Op.add 25 18 26) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v26
  have m27_0 : u27 (25)=nextBase lam m+1 := by
    apply Function.update_self
  have m27_1 : u27 (27)=0 := by
    rw [show u27 (27) = u26 (27) from Function.update_of_ne (show (27)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u28 := Function.update u27 (nextBase lam m+1) (0)
  let t28 : NState := ⟨28,u28,[],[1,0,m],1⟩
  have v27 : (OracleBlocks.Op.store 25 27).Valid w t27 := by
    simp [OracleBlocks.Op.Valid,t27,initNat,Visible,m27_0,m27_1,rightBase,nextBase,pivotBase] <;> omega
  have eval27 : (OracleBlocks.Op.store 25 27).eval m f t27=t28 := by
    simp only [OracleBlocks.Op.eval,NState.put,t27,t28,initNat,u28,m27_0,m27_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st27 : MachinePath w m f t27 t28 1 := by
    rw [←eval27]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t27 a (OracleBlocks.Op.store 25 27) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v27
  have m28_0 : u28 (20)=32 := by
    rw [show u28 (20) = u27 (20) from Function.update_of_ne (show (20)≠(nextBase lam m+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u27 (20) = u26 (20) from Function.update_of_ne (show (20)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u26 (20) = u25 (20) from Function.update_of_ne (show (20)≠(27) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u25 (20) = u24 (20) from Function.update_of_ne (show (20)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u24 (20) = u23 (20) from Function.update_of_ne (show (20)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (20) = u22 (20) from Function.update_of_ne (show (20)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (20) = u21 (20) from Function.update_of_ne (show (20)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (20) = u20 (20) from Function.update_of_ne (show (20)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u20 (20) = u16 (20) from Function.update_of_ne (show (20)≠(12) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u16 (20) = u15 (20) from Function.update_of_ne (show (20)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u15 (20) = u14 (20) from Function.update_of_ne (show (20)≠(19) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u14 (20) = u13 (20) from Function.update_of_ne (show (20)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u13 (20) = u12 (20) from Function.update_of_ne (show (20)≠(18) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u12 (20) = u11 (20) from Function.update_of_ne (show (20)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u11 (20) = u10 (20) from Function.update_of_ne (show (20)≠(17) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  have m28_1 : u28 (12)=v := by
    rw [show u28 (12) = u27 (12) from Function.update_of_ne (show (12)≠(nextBase lam m+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u27 (12) = u26 (12) from Function.update_of_ne (show (12)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u26 (12) = u25 (12) from Function.update_of_ne (show (12)≠(27) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u25 (12) = u24 (12) from Function.update_of_ne (show (12)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u24 (12) = u23 (12) from Function.update_of_ne (show (12)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (12) = u22 (12) from Function.update_of_ne (show (12)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u22 (12) = u21 (12) from Function.update_of_ne (show (12)≠(26) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u21 (12) = u20 (12) from Function.update_of_ne (show (12)≠(16) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u29 := Function.update u28 (25) (32+v)
  let t29 : NState := ⟨29,u29,[],[1,0,m],1⟩
  have v28 : (OracleBlocks.Op.add 25 20 12).Valid w t28 := by
    simp [OracleBlocks.Op.Valid,t28,initNat,Visible,m28_0,m28_1,rightBase,nextBase,pivotBase] <;> omega
  have eval28 : (OracleBlocks.Op.add 25 20 12).eval m f t28=t29 := by
    simp only [OracleBlocks.Op.eval,NState.put,t28,t29,initNat,u29,m28_0,m28_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st28 : MachinePath w m f t28 t29 1 := by
    rw [←eval28]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t28 a (OracleBlocks.Op.add 25 20 12) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v28
  have m29_0 : u29 (25)=32+v := by
    apply Function.update_self
  have m29_1 : u29 (26)=1 := by
    rw [show u29 (26) = u28 (26) from Function.update_of_ne (show (26)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u28 (26) = u27 (26) from Function.update_of_ne (show (26)≠(nextBase lam m+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u27 (26) = u26 (26) from Function.update_of_ne (show (26)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u26 (26) = u25 (26) from Function.update_of_ne (show (26)≠(27) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u25 (26) = u24 (26) from Function.update_of_ne (show (26)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u24 (26) = u23 (26) from Function.update_of_ne (show (26)≠(rightBase lam+1) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    rw [show u23 (26) = u22 (26) from Function.update_of_ne (show (26)≠(25) by first | decide | omega | (simp only [rightBase,nextBase,pivotBase]; omega)) _ _]
    apply Function.update_self
  let u30 := Function.update u29 (32+v) (1)
  let t30 : NState := ⟨30,u30,[],[1,0,m],1⟩
  have v29 : (OracleBlocks.Op.store 25 26).Valid w t29 := by
    simp [OracleBlocks.Op.Valid,t29,initNat,Visible,m29_0,m29_1,rightBase,nextBase,pivotBase] <;> omega
  have eval29 : (OracleBlocks.Op.store 25 26).eval m f t29=t30 := by
    simp only [OracleBlocks.Op.eval,NState.put,t29,t30,initNat,u30,m29_0,m29_1,reply,rightBase,nextBase,pivotBase,u0,List.append_assoc,List.cons_append,List.nil_append] <;> congr 1 <;> first | rfl | omega | (congr 1; omega)
  have st29 : MachinePath w m f t29 t30 1 := by
    rw [←eval29]
    exact fun ω a enc => block_step balancedOracleProgram ω m f t29 a (OracleBlocks.Op.store 25 26) (by intro j h; change j<1 at h; interval_cases j <;> rfl) enc v29
  have run := pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (pathTrans (st0) st1) st2) st3) st4) st5) st6) st7) st8) st9) st10) st11) st12) st13) st14) st15) st16) st17) st18) st19) st20) st21) st22) st23) st24) st25) st26) st27) st28) st29
  let data : ℕ → ℕ := fun i =>
    if i=32+v then 1 else if i=(rightBase lam)+1 then m else 0
  have high (i : ℕ) (hi : 32 ≤ i) : t30.mem i=data i := by
    change u30 i=data i
    by_cases q30 : i=(32+v)
    · subst i; simp [u30,data,rightBase,nextBase,pivotBase] <;> (try split_ifs) <;> omega
    simp only [u30,Function.update_of_ne q30]
    simp only [u29,Function.update_of_ne (show i≠25 by omega)]
    by_cases q28 : i=(nextBase lam m+1)
    · subst i; simp [u28,data,rightBase,nextBase,pivotBase] <;> (try split_ifs) <;> omega
    simp only [u28,Function.update_of_ne q28]
    simp only [u27,Function.update_of_ne (show i≠25 by omega)]
    simp only [u26,Function.update_of_ne (show i≠27 by omega)]
    simp only [u25,Function.update_of_ne (show i≠25 by omega)]
    by_cases q24 : i=(rightBase lam+1)
    · subst i; simp [u24,data,rightBase,nextBase,pivotBase] <;> (try split_ifs) <;> omega
    simp only [u24,Function.update_of_ne q24]
    simp only [u23,Function.update_of_ne (show i≠25 by omega)]
    simp only [u22,Function.update_of_ne (show i≠26 by omega)]
    simp only [u21,Function.update_of_ne (show i≠16 by omega)]
    simp only [u20,Function.update_of_ne (show i≠12 by omega)]
    simp only [u16,Function.update_of_ne (show i≠19 by omega)]
    simp only [u15,Function.update_of_ne (show i≠19 by omega)]
    simp only [u14,Function.update_of_ne (show i≠18 by omega)]
    simp only [u13,Function.update_of_ne (show i≠18 by omega)]
    simp only [u12,Function.update_of_ne (show i≠17 by omega)]
    simp only [u11,Function.update_of_ne (show i≠17 by omega)]
    simp only [u10,Function.update_of_ne (show i≠20 by omega)]
    simp only [u9,Function.update_of_ne (show i≠20 by omega)]
    simp only [u8,Function.update_of_ne (show i≠20 by omega)]
    simp only [u7,Function.update_of_ne (show i≠20 by omega)]
    simp only [u6,Function.update_of_ne (show i≠20 by omega)]
    simp only [u5,Function.update_of_ne (show i≠20 by omega)]
    simp only [u4,Function.update_of_ne (show i≠1 by omega)]
    simp only [u3,Function.update_of_ne (show i≠11 by omega)]
    simp only [u2,Function.update_of_ne (show i≠10 by omega)]
    simp only [u1,Function.update_of_ne (show i≠9 by omega)]
    simp_all [u0,data]
  have fixedreg (i : ℕ) (hi : i<32) : t30.mem i=
      if i=0 then 0 else if i=1 then 1 else if i=9 then k else if i=10 then m else if i=11 then lam
      else if i=12 then v else if i=16 then 1 else if i=17 then rightBase lam
      else if i=18 then nextBase lam m else if i=19 then pivotBase lam m else if i=20 then 32 else t30.mem i := by
    split_ifs <;> try rfl
    all_goals subst i
    all_goals simp only [t30]
    all_goals simp [u30,Function.update_apply] <;> (try split_ifs) <;> try (simp only [rightBase,nextBase,pivotBase] at *; omega)
    all_goals simp [u29]
    all_goals simp [u28,Function.update_apply] <;> (try split_ifs) <;> try (simp only [rightBase,nextBase,pivotBase] at *; omega)
    all_goals simp [u27]
    all_goals simp [u26]
    all_goals simp [u25]
    all_goals simp [u24,Function.update_apply] <;> (try split_ifs) <;> try (simp only [rightBase,nextBase,pivotBase] at *; omega)
    all_goals simp [u23]
    all_goals simp [u22]
    all_goals simp [u21]
    all_goals simp [u20]
    all_goals simp [u16]
    all_goals simp [u15]
    all_goals simp [u14]
    all_goals simp [u13]
    all_goals simp [u12]
    all_goals simp [u11]
    all_goals simp [u10]
    all_goals simp [u9]
    all_goals simp [u8]
    all_goals simp [u7]
    all_goals simp [u6]
    all_goals simp [u5]
    all_goals simp [u4]
    all_goals simp [u3]
    all_goals simp [u2]
    all_goals simp [u1]
    all_goals rfl
  refine ⟨t30,run,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · simpa using fixedreg 12 (by decide)
  · simpa using fixedreg 16 (by decide)
  · unfold BucketLayout
    exact ⟨by simpa using fixedreg 0 (by decide),by simpa using fixedreg 1 (by decide),
      by simpa using fixedreg 9 (by decide),by simpa using fixedreg 10 (by decide),by simpa using fixedreg 11 (by decide),
      by simpa using fixedreg 17 (by decide),by simpa using fixedreg 18 (by decide),
      by simpa using fixedreg 19 (by decide),by simpa using fixedreg 20 (by decide)⟩
  · exact ⟨rfl,[(0,m)],rfl,rfl,by simp [mpos]⟩
  · intro j hj
    change ChainAt m lam t30 (t30.mem (32+j)) (if j=v then [(0,m)] else [])
    rw [high _ (by omega)]
    by_cases hjv : j=v
    · subst j
      simp only [data,if_pos rfl]
      apply BucketChain.cons mpos le_rfl
      · rw [high _ (by simp [rightBase];omega)]
        simp [data,rightBase,show 33+lam+(0+1)≠32+v by omega]
      · rw [high _ (by simp [nextBase,rightBase];omega)]
        have ne1 : nextBase lam m+(0+1)≠32+v := by dsimp [nextBase,rightBase];omega
        have ne2 : nextBase lam m+(0+1)≠rightBase lam+1 := by dsimp [nextBase];omega
        simp only [data,if_neg ne1,if_neg ne2]
        exact .nil
    · have a1 : 32+j≠32+v := by omega
      have a2 : 32+j≠rightBase lam+1 := by dsimp [rightBase];omega
      simp only [hjv,if_false,data,if_neg a1,if_neg a2]
      exact .nil

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false

theorem enterLevel {w k m lam v : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (B : Bins) (good : Good m lam f (Cursor.level v B).view)
    (rep : MachineRep k m lam f s (.level v B)) (cap : 40+2*lam+4*m < 2^(w-1)) :
    ∃ t n, MachinePath w m f s t n ∧ n ≤ (k+2)*costUnit m ∧
      (if k < (B v).length then MachineRep k m lam f t (.report v (B v) [] B)
       else MachineRep k m lam f t (.grow v (B v) [] B)) := by
  obtain ⟨pc,bins⟩ := rep.specific
  have scale : v ≤ lam := good.bound
  obtain ⟨a,step1,aPC,aLayout,aV,aTotal,aHeld,aCount,cursor,top,lower,oa,ca,ia⟩ :=
    beginLevel (w:=w) f s v pc rep.layout rep.value scale (by omega) B bins
  have atrace := queryCongr rep.trace oa ia ca
  have preStack : Stacks m lam f a v (B v) [] B :=
    ⟨top,aHeld ▸ BucketChain.nil,by simp [HoldsPivots],lower⟩
  have limits : nextBase lam m+m+k+1 < 2^(w-1) := by
    have := H.2.1
    dsimp [nextBase,rightBase]
    omega
  have fields := aLayout
  obtain ⟨az,ao,ak,_,_,_,an,_,_⟩ := fields
  obtain ⟨t,ticks,step2,bound,ot,it,ct,fr⟩ := countActive f a.mem (rightBase lam) (nextBase lam m)
    (by dsimp [rightBase,nextBase];omega) limits _ _ top a 0 (by omega) aPC az ao ak cursor aCount an
    (fun _ _ => rfl)
  have st := stackCongr preStack (fun i hi => fr i (by omega) (by omega) (by omega))
    (fr 13 (by decide) (by decide) (by decide)) (fr 14 (by decide) (by decide) (by decide))
  have layoutT := layoutCongr aLayout (fun i hi => fr i (by simp at hi;omega) (by simp at hi;omega) (by simp at hi;omega))
  have tr := queryCongr atrace ot it ct
  have tv := (fr 12 (by decide) (by decide) (by decide)).trans aV
  have total := (fr 16 (by decide) (by decide) (by decide)).trans (aTotal.trans rep.total)
  have budget : 120 ≤ costUnit m := by unfold costUnit;omega
  have room := Nat.mul_le_mul_left (k+2) budget
  refine ⟨t,7+ticks,pathTrans step1 step2,?_,?_⟩
  · simp only [Nat.zero_add] at bound
    split_ifs at bound <;> omega
  · simp only [Nat.zero_add] at bound
    split_ifs at bound ⊢
    · exact ⟨layoutT,tr,tv,total,bound.1,st⟩
    · exact ⟨layoutT,tr,tv,total,bound.1,by simpa using bound.2.1,st⟩
end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2500000

def patch100 (M : ℕ → ℕ) (lam m l p : ℕ) (held : ℕ) : ℕ → ℕ := (Function.update (Function.update M (pivotBase lam m+(l+1)) p) (nextBase lam m+(l+1)) held)

theorem install100 {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (pc : s.pc=100)
    (lay : BucketLayout k m lam s) (cap : 40+2*lam+4*m < 2^(w-1)) (l r p todo held : ℕ)
    (bounds : l < p ∧ p ≤ r ∧ r ≤ m) (r3 : s.mem 3=p) (r13 : s.mem 13=todo) (r14 : s.mem 14=held)
    (r21 : s.mem 21=r) (r24 : s.mem 24=l+1) :
    ∃ t, MachinePath w m f s t 6 ∧ t.pc=46 ∧ BucketLayout k m lam t ∧
      t.mem 12=s.mem 12 ∧ t.mem 13=todo ∧ t.mem 14=l+1 ∧ t.mem 15=s.mem 15 ∧ t.mem 16=s.mem 16 ∧
      t.output=s.output ∧ t.input=s.input ∧ t.calls=s.calls ∧
      ∀ i, 32 ≤ i → t.mem i=patch100 s.mem lam m l p held i := by
  obtain ⟨z,o,k9,m10,l11,R,N,A,B⟩ := lay
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  let t := BProc m f s bb100
  have ne0_0 : 0≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_1 : 1≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_3 : 3≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_9 : 9≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_10 : 10≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_11 : 11≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_12 : 12≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_13 : 13≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_14 : 14≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_15 : 15≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_16 : 16≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_17 : 17≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_18 : 18≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_19 : 19≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_20 : 20≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_21 : 21≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_23 : 23≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_24 : 24≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_25 : 25≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_0 : 0≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_1 : 1≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_3 : 3≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_9 : 9≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_10 : 10≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_11 : 11≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_12 : 12≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_13 : 13≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_14 : 14≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_15 : 15≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_16 : 16≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_17 : 17≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_18 : 18≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_19 : 19≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_20 : 20≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_21 : 21≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_23 : 23≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_24 : 24≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_25 : 25≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ok : AllValid w m f s bb100 := by
    simp [AllValid,OracleBlocks.Op.Valid,Visible,bb100,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25] <;> dsimp only [rightBase,nextBase,pivotBase] at * <;> omega
  have stepT : MachinePath w m f s t 6 := path100 pc ok
  have same (i : ℕ) (hi : i<32) (other : i≠13 ∧ i≠14 ∧ i≠15 ∧ i≠16 ∧ i≠23 ∧ i≠25) : t.mem i=s.mem i := by
    have q0 : i≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    have q1 : i≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    obtain ⟨h13,h14,h15,h16,h23,h25⟩ := other
    simp [t,BProc,bb100,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25,h13,h14,h15,h16,h23,h25,q0,q1]
  have lay2 : BucketLayout k m lam t :=
    ⟨(same 0 (by decide) (by decide)).trans z,(same 1 (by decide) (by decide)).trans o,(same 9 (by decide) (by decide)).trans k9,(same 10 (by decide) (by decide)).trans m10,(same 11 (by decide) (by decide)).trans l11,(same 17 (by decide) (by decide)).trans R,(same 18 (by decide) (by decide)).trans N,(same 19 (by decide) (by decide)).trans A,(same 20 (by decide) (by decide)).trans B⟩
  refine ⟨t,stepT,rfl,lay2,same 12 (by decide) (by decide),?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try (solve | simp [t,BProc,bb100,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25])
  intro i hi
  have h13 : i≠13 := by omega
  have h14 : i≠14 := by omega
  have h15 : i≠15 := by omega
  have h16 : i≠16 := by omega
  have h23 : i≠23 := by omega
  have h25 : i≠25 := by omega
  simp [t,BProc,List.foldl_cons,List.foldl_nil,bb100,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25,h13,h14,h15,h16,h23,h25,patch100,Nat.add_zero,Function.update_self]
  all_goals simp only [Function.update_apply] <;> (repeat' split_ifs) <;> omega

def patch84 (M : ℕ → ℕ) (lam m l p : ℕ) (r todo held : ℕ) : ℕ → ℕ := (Function.update (Function.update (Function.update (Function.update (Function.update M (rightBase lam+(l+1)) p) (pivotBase lam m+(l+1)) p) (nextBase lam m+(l+1)) held) (rightBase lam+(p+1)) r) (nextBase lam m+(p+1)) todo)

theorem install84 {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (pc : s.pc=84)
    (lay : BucketLayout k m lam s) (cap : 40+2*lam+4*m < 2^(w-1)) (l r p todo held : ℕ)
    (bounds : l < p ∧ p < r ∧ r ≤ m) (r3 : s.mem 3=p) (r13 : s.mem 13=todo) (r14 : s.mem 14=held)
    (r21 : s.mem 21=r) (r24 : s.mem 24=l+1) :
    ∃ t, MachinePath w m f s t 16 ∧ t.pc=46 ∧ BucketLayout k m lam t ∧
      t.mem 12=s.mem 12 ∧ t.mem 13=p+1 ∧ t.mem 14=l+1 ∧ t.mem 15=s.mem 15+1 ∧ t.mem 16=s.mem 16+1 ∧
      t.output=s.output ∧ t.input=s.input ∧ t.calls=s.calls ∧
      ∀ i, 32 ≤ i → t.mem i=patch84 s.mem lam m l p r todo held i := by
  obtain ⟨z,o,k9,m10,l11,R,N,A,B⟩ := lay
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  let t := BProc m f s bb84
  have ne0_0 : 0≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_1 : 1≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_3 : 3≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_9 : 9≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_10 : 10≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_11 : 11≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_12 : 12≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_13 : 13≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_14 : 14≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_15 : 15≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_16 : 16≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_17 : 17≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_18 : 18≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_19 : 19≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_20 : 20≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_21 : 21≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_23 : 23≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_24 : 24≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne0_25 : 25≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_0 : 0≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_1 : 1≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_3 : 3≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_9 : 9≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_10 : 10≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_11 : 11≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_12 : 12≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_13 : 13≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_14 : 14≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_15 : 15≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_16 : 16≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_17 : 17≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_18 : 18≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_19 : 19≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_20 : 20≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_21 : 21≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_23 : 23≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_24 : 24≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne1_25 : 25≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_0 : 0≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_1 : 1≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_3 : 3≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_9 : 9≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_10 : 10≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_11 : 11≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_12 : 12≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_13 : 13≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_14 : 14≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_15 : 15≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_16 : 16≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_17 : 17≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_18 : 18≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_19 : 19≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_20 : 20≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_21 : 21≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_23 : 23≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_24 : 24≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne2_25 : 25≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_0 : 0≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_1 : 1≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_3 : 3≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_9 : 9≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_10 : 10≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_11 : 11≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_12 : 12≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_13 : 13≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_14 : 14≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_15 : 15≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_16 : 16≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_17 : 17≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_18 : 18≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_19 : 19≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_20 : 20≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_21 : 21≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_23 : 23≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_24 : 24≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne3_25 : 25≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_0 : 0≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_1 : 1≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_3 : 3≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_9 : 9≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_10 : 10≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_11 : 11≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_12 : 12≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_13 : 13≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_14 : 14≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_15 : 15≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_16 : 16≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_17 : 17≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_18 : 18≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_19 : 19≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_20 : 20≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_21 : 21≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_23 : 23≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_24 : 24≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ne4_25 : 25≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
  have ok : AllValid w m f s bb84 := by
    simp [AllValid,OracleBlocks.Op.Valid,Visible,bb84,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25,ne2_0,ne2_1,ne2_3,ne2_9,ne2_10,ne2_11,ne2_12,ne2_13,ne2_14,ne2_15,ne2_16,ne2_17,ne2_18,ne2_19,ne2_20,ne2_21,ne2_23,ne2_24,ne2_25,ne3_0,ne3_1,ne3_3,ne3_9,ne3_10,ne3_11,ne3_12,ne3_13,ne3_14,ne3_15,ne3_16,ne3_17,ne3_18,ne3_19,ne3_20,ne3_21,ne3_23,ne3_24,ne3_25,ne4_0,ne4_1,ne4_3,ne4_9,ne4_10,ne4_11,ne4_12,ne4_13,ne4_14,ne4_15,ne4_16,ne4_17,ne4_18,ne4_19,ne4_20,ne4_21,ne4_23,ne4_24,ne4_25] <;> dsimp only [rightBase,nextBase,pivotBase] at * <;> omega
  have stepT : MachinePath w m f s t 16 := path84 pc ok
  have same (i : ℕ) (hi : i<32) (other : i≠13 ∧ i≠14 ∧ i≠15 ∧ i≠16 ∧ i≠23 ∧ i≠25) : t.mem i=s.mem i := by
    have q0 : i≠rightBase lam+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    have q1 : i≠pivotBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    have q2 : i≠nextBase lam m+(l+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    have q3 : i≠rightBase lam+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    have q4 : i≠nextBase lam m+(p+1) := by dsimp only [rightBase,nextBase,pivotBase];omega
    obtain ⟨h13,h14,h15,h16,h23,h25⟩ := other
    simp [t,BProc,bb84,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25,ne2_0,ne2_1,ne2_3,ne2_9,ne2_10,ne2_11,ne2_12,ne2_13,ne2_14,ne2_15,ne2_16,ne2_17,ne2_18,ne2_19,ne2_20,ne2_21,ne2_23,ne2_24,ne2_25,ne3_0,ne3_1,ne3_3,ne3_9,ne3_10,ne3_11,ne3_12,ne3_13,ne3_14,ne3_15,ne3_16,ne3_17,ne3_18,ne3_19,ne3_20,ne3_21,ne3_23,ne3_24,ne3_25,ne4_0,ne4_1,ne4_3,ne4_9,ne4_10,ne4_11,ne4_12,ne4_13,ne4_14,ne4_15,ne4_16,ne4_17,ne4_18,ne4_19,ne4_20,ne4_21,ne4_23,ne4_24,ne4_25,h13,h14,h15,h16,h23,h25,q0,q1,q2,q3,q4]
  have lay2 : BucketLayout k m lam t :=
    ⟨(same 0 (by decide) (by decide)).trans z,(same 1 (by decide) (by decide)).trans o,(same 9 (by decide) (by decide)).trans k9,(same 10 (by decide) (by decide)).trans m10,(same 11 (by decide) (by decide)).trans l11,(same 17 (by decide) (by decide)).trans R,(same 18 (by decide) (by decide)).trans N,(same 19 (by decide) (by decide)).trans A,(same 20 (by decide) (by decide)).trans B⟩
  refine ⟨t,stepT,rfl,lay2,same 12 (by decide) (by decide),?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try (solve | simp [t,BProc,bb84,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25,ne2_0,ne2_1,ne2_3,ne2_9,ne2_10,ne2_11,ne2_12,ne2_13,ne2_14,ne2_15,ne2_16,ne2_17,ne2_18,ne2_19,ne2_20,ne2_21,ne2_23,ne2_24,ne2_25,ne3_0,ne3_1,ne3_3,ne3_9,ne3_10,ne3_11,ne3_12,ne3_13,ne3_14,ne3_15,ne3_16,ne3_17,ne3_18,ne3_19,ne3_20,ne3_21,ne3_23,ne3_24,ne3_25,ne4_0,ne4_1,ne4_3,ne4_9,ne4_10,ne4_11,ne4_12,ne4_13,ne4_14,ne4_15,ne4_16,ne4_17,ne4_18,ne4_19,ne4_20,ne4_21,ne4_23,ne4_24,ne4_25])
  intro i hi
  have h13 : i≠13 := by omega
  have h14 : i≠14 := by omega
  have h15 : i≠15 := by omega
  have h16 : i≠16 := by omega
  have h23 : i≠23 := by omega
  have h25 : i≠25 := by omega
  simp [t,BProc,List.foldl_cons,List.foldl_nil,bb84,OracleBlocks.Op.eval,NState.put,z,o,R,N,A,r3,r13,r14,r21,r24,Function.update_of_ne,ne0_0,ne0_1,ne0_3,ne0_9,ne0_10,ne0_11,ne0_12,ne0_13,ne0_14,ne0_15,ne0_16,ne0_17,ne0_18,ne0_19,ne0_20,ne0_21,ne0_23,ne0_24,ne0_25,ne1_0,ne1_1,ne1_3,ne1_9,ne1_10,ne1_11,ne1_12,ne1_13,ne1_14,ne1_15,ne1_16,ne1_17,ne1_18,ne1_19,ne1_20,ne1_21,ne1_23,ne1_24,ne1_25,ne2_0,ne2_1,ne2_3,ne2_9,ne2_10,ne2_11,ne2_12,ne2_13,ne2_14,ne2_15,ne2_16,ne2_17,ne2_18,ne2_19,ne2_20,ne2_21,ne2_23,ne2_24,ne2_25,ne3_0,ne3_1,ne3_3,ne3_9,ne3_10,ne3_11,ne3_12,ne3_13,ne3_14,ne3_15,ne3_16,ne3_17,ne3_18,ne3_19,ne3_20,ne3_21,ne3_23,ne3_24,ne3_25,ne4_0,ne4_1,ne4_3,ne4_9,ne4_10,ne4_11,ne4_12,ne4_13,ne4_14,ne4_15,ne4_16,ne4_17,ne4_18,ne4_19,ne4_20,ne4_21,ne4_23,ne4_24,ne4_25,h13,h14,h15,h16,h23,h25,patch84,Nat.add_zero,Function.update_self]
  all_goals simp only [Function.update_apply] <;> (repeat' split_ifs) <;> omega
end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000

def pushImage (M : ℕ → ℕ) (lam m l r weight : ℕ) :=
  Function.update (Function.update (Function.update M (rightBase lam+(l+1)) r)
    (nextBase lam m+(l+1)) (M (32+weight))) (32+weight) (l+1)

def pushWords (left right value : ℕ) : List OracleBlocks.Op :=
  [.add 26 left 1,.add 25 17 26,.store 25 right,.add 25 20 value,.load 27 25,
   .add 25 18 26,.store 25 27,.add 25 20 value,.store 25 26]

theorem pushWordsSpec {w m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState)
    (i j k l r v : ℕ) (ilo : i<25) (jlo : j<25) (klo : k<25)
    (vi : Visible i) (vj : Visible j) (vk : Visible k)
    (left : s.mem i=l) (right : s.mem j=r) (val : s.mem k=v)
    (one : s.mem 1=1) (R : s.mem 17=rightBase lam) (N : s.mem 18=nextBase lam m) (B : s.mem 20=32)
    (span : l < r ∧ r ≤ m) (weight : v ≤ lam) (cap : 40+2*lam+4*m < 2^(w-1)) :
    let a := BProc m f s (pushWords i j k)
    AllValid w m f s (pushWords i j k) ∧ a.pc=s.pc+9 ∧ a.output=s.output ∧
      a.input=s.input ∧ a.calls=s.calls ∧
      (∀ x, x<32 → x≠25 → x≠26 → x≠27 → a.mem x=s.mem x) ∧
      ∀ x, 32 ≤ x → a.mem x=pushImage s.mem lam m l r v x := by
  let addrR := rightBase lam+(l+1)
  let addrN := nextBase lam m+(l+1)
  let addrB := 32+v
  have limits : 32 ≤ addrB ∧ addrB < addrR ∧ addrR < addrN ∧ addrN < 2^w := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show w-1 ≤ w by omega)
    dsimp [addrB,addrR,addrN,rightBase,nextBase];omega
  let u0 := s.mem
  let t0 := s
  let u1 := Function.update u0 (26) (l+1)
  let t1 : NState := {s with pc:=s.pc+1,mem:=u1}
  have m0_0 : t0.mem (i)=l := by
    change u0 (i)=l
    all_goals exact left
  have m0_1 : t0.mem (1)=1 := by
    change u0 (1)=1
    all_goals exact one
  have e0 : (.add 26 i 1 : OracleBlocks.Op).eval m f t0=t1 := by
    simp only [OracleBlocks.Op.eval,NState.put,m0_0,m0_1]
    rfl
  have v0 : (.add 26 i 1 : OracleBlocks.Op).Valid w t0 := by
    simp only [OracleBlocks.Op.Valid,m0_0,m0_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u2 := Function.update u1 (25) (addrR)
  let t2 : NState := {s with pc:=s.pc+2,mem:=u2}
  have m1_0 : t1.mem (17)=rightBase lam := by
    change u1 (17)=rightBase lam
    simp only [u1,Function.update_of_ne (show (17)≠(26) by omega)]
    all_goals exact R
  have m1_1 : t1.mem (26)=l+1 := by
    change u1 (26)=l+1
    exact Function.update_self (26) (l+1) u0
  have e1 : (.add 25 17 26 : OracleBlocks.Op).eval m f t1=t2 := by
    simp only [OracleBlocks.Op.eval,NState.put,m1_0,m1_1]
    rfl
  have v1 : (.add 25 17 26 : OracleBlocks.Op).Valid w t1 := by
    simp only [OracleBlocks.Op.Valid,m1_0,m1_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u3 := Function.update u2 (addrR) (r)
  let t3 : NState := {s with pc:=s.pc+3,mem:=u3}
  have m2_0 : t2.mem (25)=addrR := by
    change u2 (25)=addrR
    exact Function.update_self (25) (addrR) u1
  have m2_1 : t2.mem (j)=r := by
    change u2 (j)=r
    simp only [u2,Function.update_of_ne (show (j)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (j)≠(26) by omega)]
    all_goals exact right
  have e2 : (.store 25 j : OracleBlocks.Op).eval m f t2=t3 := by
    simp only [OracleBlocks.Op.eval,NState.put,m2_0,m2_1]
    rfl
  have v2 : (.store 25 j : OracleBlocks.Op).Valid w t2 := by
    simp only [OracleBlocks.Op.Valid,m2_0,m2_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u4 := Function.update u3 (25) (addrB)
  let t4 : NState := {s with pc:=s.pc+4,mem:=u4}
  have m3_0 : t3.mem (20)=32 := by
    change u3 (20)=32
    simp only [u3,Function.update_of_ne (show (20)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (20)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (20)≠(26) by omega)]
    all_goals exact B
  have m3_1 : t3.mem (k)=v := by
    change u3 (k)=v
    simp only [u3,Function.update_of_ne (show (k)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (k)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (k)≠(26) by omega)]
    all_goals exact val
  have e3 : (.add 25 20 k : OracleBlocks.Op).eval m f t3=t4 := by
    simp only [OracleBlocks.Op.eval,NState.put,m3_0,m3_1]
    rfl
  have v3 : (.add 25 20 k : OracleBlocks.Op).Valid w t3 := by
    simp only [OracleBlocks.Op.Valid,m3_0,m3_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u5 := Function.update u4 (27) (s.mem addrB)
  let t5 : NState := {s with pc:=s.pc+5,mem:=u5}
  have m4_0 : t4.mem (25)=addrB := by
    change u4 (25)=addrB
    exact Function.update_self (25) (addrB) u3
  have m4_1 : t4.mem (addrB)=s.mem addrB := by
    change u4 (addrB)=s.mem addrB
    simp only [u4,Function.update_of_ne (show (addrB)≠(25) by omega)]
    simp only [u3,Function.update_of_ne (show (addrB)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (addrB)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (addrB)≠(26) by omega)]
    all_goals rfl
  have e4 : (.load 27 25 : OracleBlocks.Op).eval m f t4=t5 := by
    simp only [OracleBlocks.Op.eval,NState.put,m4_0,m4_1]
    rfl
  have v4 : (.load 27 25 : OracleBlocks.Op).Valid w t4 := by
    simp only [OracleBlocks.Op.Valid,m4_0,m4_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u6 := Function.update u5 (25) (addrN)
  let t6 : NState := {s with pc:=s.pc+6,mem:=u6}
  have m5_0 : t5.mem (18)=nextBase lam m := by
    change u5 (18)=nextBase lam m
    simp only [u5,Function.update_of_ne (show (18)≠(27) by omega)]
    simp only [u4,Function.update_of_ne (show (18)≠(25) by omega)]
    simp only [u3,Function.update_of_ne (show (18)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (18)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (18)≠(26) by omega)]
    all_goals exact N
  have m5_1 : t5.mem (26)=l+1 := by
    change u5 (26)=l+1
    simp only [u5,Function.update_of_ne (show (26)≠(27) by omega)]
    simp only [u4,Function.update_of_ne (show (26)≠(25) by omega)]
    simp only [u3,Function.update_of_ne (show (26)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (26)≠(25) by omega)]
    exact Function.update_self (26) (l+1) u0
  have e5 : (.add 25 18 26 : OracleBlocks.Op).eval m f t5=t6 := by
    simp only [OracleBlocks.Op.eval,NState.put,m5_0,m5_1]
    rfl
  have v5 : (.add 25 18 26 : OracleBlocks.Op).Valid w t5 := by
    simp only [OracleBlocks.Op.Valid,m5_0,m5_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u7 := Function.update u6 (addrN) (s.mem addrB)
  let t7 : NState := {s with pc:=s.pc+7,mem:=u7}
  have m6_0 : t6.mem (25)=addrN := by
    change u6 (25)=addrN
    exact Function.update_self (25) (addrN) u5
  have m6_1 : t6.mem (27)=s.mem addrB := by
    change u6 (27)=s.mem addrB
    simp only [u6,Function.update_of_ne (show (27)≠(25) by omega)]
    exact Function.update_self (27) (s.mem addrB) u4
  have e6 : (.store 25 27 : OracleBlocks.Op).eval m f t6=t7 := by
    simp only [OracleBlocks.Op.eval,NState.put,m6_0,m6_1]
    rfl
  have v6 : (.store 25 27 : OracleBlocks.Op).Valid w t6 := by
    simp only [OracleBlocks.Op.Valid,m6_0,m6_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u8 := Function.update u7 (25) (addrB)
  let t8 : NState := {s with pc:=s.pc+8,mem:=u8}
  have m7_0 : t7.mem (20)=32 := by
    change u7 (20)=32
    simp only [u7,Function.update_of_ne (show (20)≠(addrN) by omega)]
    simp only [u6,Function.update_of_ne (show (20)≠(25) by omega)]
    simp only [u5,Function.update_of_ne (show (20)≠(27) by omega)]
    simp only [u4,Function.update_of_ne (show (20)≠(25) by omega)]
    simp only [u3,Function.update_of_ne (show (20)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (20)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (20)≠(26) by omega)]
    all_goals exact B
  have m7_1 : t7.mem (k)=v := by
    change u7 (k)=v
    simp only [u7,Function.update_of_ne (show (k)≠(addrN) by omega)]
    simp only [u6,Function.update_of_ne (show (k)≠(25) by omega)]
    simp only [u5,Function.update_of_ne (show (k)≠(27) by omega)]
    simp only [u4,Function.update_of_ne (show (k)≠(25) by omega)]
    simp only [u3,Function.update_of_ne (show (k)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (k)≠(25) by omega)]
    simp only [u1,Function.update_of_ne (show (k)≠(26) by omega)]
    all_goals exact val
  have e7 : (.add 25 20 k : OracleBlocks.Op).eval m f t7=t8 := by
    simp only [OracleBlocks.Op.eval,NState.put,m7_0,m7_1]
    rfl
  have v7 : (.add 25 20 k : OracleBlocks.Op).Valid w t7 := by
    simp only [OracleBlocks.Op.Valid,m7_0,m7_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  let u9 := Function.update u8 (addrB) (l+1)
  let t9 : NState := {s with pc:=s.pc+9,mem:=u9}
  have m8_0 : t8.mem (25)=addrB := by
    change u8 (25)=addrB
    exact Function.update_self (25) (addrB) u7
  have m8_1 : t8.mem (26)=l+1 := by
    change u8 (26)=l+1
    simp only [u8,Function.update_of_ne (show (26)≠(25) by omega)]
    simp only [u7,Function.update_of_ne (show (26)≠(addrN) by omega)]
    simp only [u6,Function.update_of_ne (show (26)≠(25) by omega)]
    simp only [u5,Function.update_of_ne (show (26)≠(27) by omega)]
    simp only [u4,Function.update_of_ne (show (26)≠(25) by omega)]
    simp only [u3,Function.update_of_ne (show (26)≠(addrR) by omega)]
    simp only [u2,Function.update_of_ne (show (26)≠(25) by omega)]
    exact Function.update_self (26) (l+1) u0
  have e8 : (.store 25 26 : OracleBlocks.Op).eval m f t8=t9 := by
    simp only [OracleBlocks.Op.eval,NState.put,m8_0,m8_1]
    rfl
  have v8 : (.store 25 26 : OracleBlocks.Op).Valid w t8 := by
    simp only [OracleBlocks.Op.Valid,m8_0,m8_1]
    simp [Visible] at vi vj vk ⊢ <;> omega
  have valid : AllValid w m f t0 (pushWords i j k) := by
    simp only [pushWords,AllValid,e0,e1,e2,e3,e4,e5,e6,e7,e8,v0,v1,v2,v3,v4,v5,v6,v7,v8,and_self]
  have done : BProc m f t0 (pushWords i j k)=t9 := by
    simp only [BProc,pushWords,List.foldl_cons,List.foldl_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  change AllValid w m f t0 _ ∧ _
  refine ⟨valid,?_⟩
  change (BProc m f t0 _).pc=_ ∧ _
  rw [done]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro x xl x25 x26 x27
    change u9 x = s.mem x
    simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,u0,Function.update_of_ne x25,Function.update_of_ne x26,Function.update_of_ne x27,Function.update_of_ne (show x≠addrR by omega),Function.update_of_ne (show x≠addrN by omega),Function.update_of_ne (show x≠addrB by omega)]
  · intro x xl
    change u9 x=pushImage s.mem lam m l r v x
    have qr : rightBase lam+(l+1)=addrR := rfl
    have qn : nextBase lam m+(l+1)=addrN := rfl
    have qb : 32+v=addrB := rfl
    simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,u0,pushImage,qr,qn,qb,Function.update_apply,show x≠25 by omega,show x≠26 by omega,show x≠27 by omega,if_false]
end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem patch84_right (M : ℕ → ℕ) (lam m l p r todo held : ℕ) (bounds : l < p ∧ p < r ∧ r ≤ m) (q : ℕ) (hq : q < m) :
    patch84 M lam m l p r todo held (rightBase lam+(q+1)) = if q=l then p else if q=p then r else M (rightBase lam+(q+1)) := by
  simp only [patch84,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch84_next (M : ℕ → ℕ) (lam m l p r todo held : ℕ) (bounds : l < p ∧ p < r ∧ r ≤ m) (q : ℕ) (hq : q < m) :
    patch84 M lam m l p r todo held (nextBase lam m+(q+1)) = if q=l then held else if q=p then todo else M (nextBase lam m+(q+1)) := by
  simp only [patch84,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch84_pivot (M : ℕ → ℕ) (lam m l p r todo held : ℕ) (bounds : l < p ∧ p < r ∧ r ≤ m) (q : ℕ) (hq : q < m) :
    patch84 M lam m l p r todo held (pivotBase lam m+(q+1)) = if q=l then p else M (pivotBase lam m+(q+1)) := by
  simp only [patch84,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch84_bucket (M : ℕ → ℕ) (lam m l p r todo held : ℕ) (bounds : l < p ∧ p < r ∧ r ≤ m) (q : ℕ) (hq : q ≤ lam) :
    patch84 M lam m l p r todo held (32+q) = M (32+q) := by
  simp only [patch84,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch100_right (M : ℕ → ℕ) (lam m l p held : ℕ) (bounds : l < p ∧ p ≤ m) (q : ℕ) (hq : q < m) :
    patch100 M lam m l p held (rightBase lam+(q+1)) = M (rightBase lam+(q+1)) := by
  simp only [patch100,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch100_next (M : ℕ → ℕ) (lam m l p held : ℕ) (bounds : l < p ∧ p ≤ m) (q : ℕ) (hq : q < m) :
    patch100 M lam m l p held (nextBase lam m+(q+1)) = if q=l then held else M (nextBase lam m+(q+1)) := by
  simp only [patch100,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch100_pivot (M : ℕ → ℕ) (lam m l p held : ℕ) (bounds : l < p ∧ p ≤ m) (q : ℕ) (hq : q < m) :
    patch100 M lam m l p held (pivotBase lam m+(q+1)) = if q=l then p else M (pivotBase lam m+(q+1)) := by
  simp only [patch100,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem patch100_bucket (M : ℕ → ℕ) (lam m l p held : ℕ) (bounds : l < p ∧ p ≤ m) (q : ℕ) (hq : q ≤ lam) :
    patch100 M lam m l p held (32+q) = M (32+q) := by
  simp only [patch100,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem pushImage_right (M : ℕ → ℕ) (lam m l r v : ℕ) (bounds : l < r ∧ r ≤ m ∧ v ≤ lam) (q : ℕ) (hq : q < m) :
    pushImage M lam m l r v (rightBase lam+(q+1)) = if q=l then r else M (rightBase lam+(q+1)) := by
  simp only [pushImage,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem pushImage_next (M : ℕ → ℕ) (lam m l r v : ℕ) (bounds : l < r ∧ r ≤ m ∧ v ≤ lam) (q : ℕ) (hq : q < m) :
    pushImage M lam m l r v (nextBase lam m+(q+1)) = if q=l then M (32+v) else M (nextBase lam m+(q+1)) := by
  simp only [pushImage,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem pushImage_pivot (M : ℕ → ℕ) (lam m l r v : ℕ) (bounds : l < r ∧ r ≤ m ∧ v ≤ lam) (q : ℕ) (hq : q < m) :
    pushImage M lam m l r v (pivotBase lam m+(q+1)) = M (pivotBase lam m+(q+1)) := by
  simp only [pushImage,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega

theorem pushImage_bucket (M : ℕ → ℕ) (lam m l r v : ℕ) (bounds : l < r ∧ r ≤ m ∧ v ≤ lam) (q : ℕ) (hq : q ≤ lam) :
    pushImage M lam m l r v (32+q) = if q=v then l+1 else M (32+q) := by
  simp only [pushImage,rightBase,nextBase,pivotBase,Function.update_apply]
  split_ifs <;> omega
end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def addBin (B : Bins) (v : ℕ) (I : Seg) : Bins := Function.update B v (I::B v)

theorem pushPreserves {m lam l r v top : ℕ} {f : ℕ → ℕ → ℕ} {s t : NState}
    {B : Bins} {held : List Seg} (bound : l < r ∧ r ≤ m ∧ v ≤ lam) (low : v < top) (hi : top ≤ lam)
    (heap : ∀ i, 32 ≤ i → t.mem i=pushImage s.mem lam m l r v i)
    (old : BucketState m lam s top B) (hH : ChainAt m lam s (s.mem 14) held)
    (cached : HoldsPivots m lam f s held) (hd : t.mem 14=s.mem 14)
    (freshH : ∀ I∈held, I.1≠l) (freshB : ∀ j<top, ∀ I∈B j, I.1≠l) :
    BucketState m lam t top (addBin B v (l,r)) ∧ ChainAt m lam t (t.mem 14) held ∧ HoldsPivots m lam f t held := by
  have rr (q : ℕ) (hq : q < m) := (heap (rightBase lam+(q+1)) (by dsimp [rightBase];omega)).trans
    (pushImage_right s.mem lam m l r v bound q hq)
  have nn (q : ℕ) (hq : q < m) := (heap (nextBase lam m+(q+1)) (by dsimp [nextBase,rightBase];omega)).trans
    (pushImage_next s.mem lam m l r v bound q hq)
  have aa (q : ℕ) (hq : q < m) := (heap (pivotBase lam m+(q+1)) (by dsimp [pivotBase,nextBase,rightBase];omega)).trans
    (pushImage_pivot s.mem lam m l r v bound q hq)
  have bb (j : ℕ) (hj : j ≤ lam) := (heap (32+j) (by omega)).trans (pushImage_bucket s.mem lam m l r v bound j hj)
  have pass {p L} (c : ChainAt m lam s p L) (fresh : ∀ I∈L, I.1≠l) : ChainAt m lam t p L := by
    refine chainCongr c ?_
    intro I hI
    have := chainFields c hI
    exact ⟨by simpa [fresh _ hI] using rr I.1 (by omega),by simpa [fresh _ hI] using nn I.1 (by omega)⟩
  refine ⟨?_,hd ▸ pass hH freshH,fun I hI => ?_⟩
  · intro j hj
    rw [bb j (by omega)]
    by_cases eq : j=v
    · subst j
      simp only [addBin,Function.update_self,if_true]
      refine BucketChain.cons bound.1 bound.2.1 ?_ ?_
      · simpa using rr l (by omega)
      · rw [nn l (by omega),if_pos rfl]
        exact pass (old v low) (freshB v low)
    · simp only [addBin,Function.update_of_ne eq,if_neg eq]
      exact pass (old j hj) (freshB j hj)
  · have := chainFields hH hI
    exact (aa I.1 (by omega)).trans (cached I hI)

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks

theorem lowerRead {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (lay : BucketLayout k m lam s)
    (l r p : ℕ) (bounds : l < p ∧ p ≤ r ∧ r ≤ m) (pc : s.pc=110)
    (head : s.mem 14=l+1) (right : s.mem (rightBase lam+(l+1))=r)
    (pivot : s.mem (pivotBase lam m+(l+1))=p) (cap : 40+2*lam+4*m < 2^(w-1)) :
    ∃ t, MachinePath w m f s t 11 ∧ t.pc=(if l < p-1 then 122 else 121) ∧
      t.mem 14=s.mem (nextBase lam m+(l+1)) ∧ t.mem 2=l ∧ t.mem 21=r ∧ t.mem 3=p ∧ t.mem 4=p-1 ∧
      t.output=s.output ∧ t.input=s.input ∧ t.calls=s.calls ∧
      ∀ i, i≠2 → i≠3 → i≠4 → i≠14 → i≠21 → i≠24 → i≠25 → t.mem i=s.mem i := by
  obtain ⟨z,o,_,_,_,R,N,A,_⟩ := lay
  let t := BProc m f s bb110
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  let rr := rightBase lam+(l+1)
  let nn := nextBase lam m+(l+1)
  let aa := pivotBase lam m+(l+1)
  have byR : 32 ≤ rr := by dsimp [rr,rightBase];omega
  have byN : 32 ≤ nn := by dsimp [nn,nextBase,rightBase];omega
  have byA : 32 ≤ aa := by dsimp [aa,pivotBase,nextBase,rightBase];omega
  have rn : rr≠25 ∧ rr≠24 ∧ rr≠14 ∧ rr≠2 := by omega
  have nn' : nn≠25 ∧ nn≠24 := by omega
  have an : aa≠25 ∧ aa≠24 ∧ aa≠14 ∧ aa≠2 ∧ aa≠21 := by omega
  change s.mem rr=r at right
  change s.mem aa=p at pivot
  have fp : rightBase lam+(l+1)=rr := rfl
  have fnn : nextBase lam m+(l+1)=nn := rfl
  have fa : pivotBase lam m+(l+1)=aa := rfl
  have ok : AllValid w m f s bb110 := by
    simp [AllValid,bb110,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,Visible,R,N,A,z,o,head,fp,fnn,fa,
      Function.update_of_ne,rn.1,rn.2.1,rn.2.2.1,rn.2.2.2,nn'.1,nn'.2,
      an.1,an.2.1,an.2.2.1,an.2.2.2.1,an.2.2.2.2,right,pivot] <;> dsimp only [rr,nn,aa,rightBase,nextBase,pivotBase] at * <;> omega
  refine ⟨t,path110 pc ok,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try (solve | simp [t,BProc,bb110,OracleBlocks.Op.eval,NState.put,pc,head,z,o,R,N,A,fp,fnn,fa,
    Function.update_of_ne,rn.1,rn.2.1,rn.2.2.1,rn.2.2.2,nn'.1,nn'.2,
    an.1,an.2.1,an.2.2.1,an.2.2.2.1,an.2.2.2.2,right,pivot])
  intro i h2 h3 h4 h14 h21 h24 h25
  simp [t,BProc,bb110,OracleBlocks.Op.eval,NState.put,Function.update_of_ne,h2,h3,h4,h14,h21,h24,h25]

theorem queryBlock {w m : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (i j l r : ℕ) (vi : Visible i)
    (vj : Visible j) (one : s.mem 1=1) (left : s.mem i=l) (right : s.mem j=r)
    (bounds : l < r ∧ r ≤ m) (wide : 1 < 2^w ∧ m < 2^w) (tr : QueryTrace m s)
    (link : Linked s.pc [.write 1,.write i,.write j,.read 22]) :
    let t := {s with pc:=s.pc+4,mem:=Function.update s.mem 22 (f l r),output:=s.output++[1,l,r],calls:=s.calls+1}
    MachinePath w m f s t 4 ∧ QueryTrace m t := by
  let ops : List OracleBlocks.Op := [.write 1,.write i,.write j,.read 22]
  obtain ⟨inp,Q,out,cnt,hq⟩ := tr
  have reply : oracleReply m f (s.output++[1,l,r])=f l r := by simp [oracleReply,bounds]
  have ok : AllValid w m f s ops := by
    simp [ops,AllValid,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,Visible] at vi vj ⊢
    rw [one,left,right]
    omega
  have path := pathBB ops s link ok (by simp [ops,Linear,falls])
  refine ⟨?_,⟨inp,Q++[(l,r)],?_,by simp [cnt],?_⟩⟩
  · simpa [BProc,ops,tickCount,OracleBlocks.Op.code,OracleBlocks.Op.eval,NState.put,inp,one,left,right,reply,List.append_assoc] using path
  · simp [out,List.append_assoc]
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hq _ h
    · obtain rfl := List.mem_singleton.mp h
      exact bounds

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem pushHighCongr {M M' : ℕ → ℕ} (same : ∀ i, 32 ≤ i → M i=M' i)
    (lam m l r v x : ℕ) (hx : 32 ≤ x) :
    pushImage M lam m l r v x=pushImage M' lam m l r v x := by
  simp only [pushImage,Function.update_apply, same x hx,same (32+v) (by omega)]

theorem linkedPush {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (lay : BucketLayout k m lam s)
    (i j k' l r v : ℕ) (ilo : i<25) (jlo : j<25) (klo : k'<25)
    (vi : Visible i) (vj : Visible j) (vk : Visible k')
    (left : s.mem i=l) (right : s.mem j=r) (val : s.mem k'=v) (span : l < r ∧ r ≤ m)
    (weight : v ≤ lam) (cap : 40+2*lam+4*m < 2^(w-1)) (link : Linked s.pc (pushWords i j k')) :
    ∃ t, MachinePath w m f s t 9 ∧ t.pc=s.pc+9 ∧ t.output=s.output ∧ t.input=s.input ∧ t.calls=s.calls ∧
      (∀ x, x<32 → x≠25 → x≠26 → x≠27 → t.mem x=s.mem x) ∧
      ∀ x, 32 ≤ x → t.mem x=pushImage s.mem lam m l r v x := by
  obtain ⟨_,one,_,_,_,R,N,_,B⟩ := lay
  obtain ⟨ok,post⟩ := pushWordsSpec f s i j k' l r v ilo jlo klo vi vj vk left right val one R N B span weight cap
  exact ⟨_,pathBB _ _ link ok (by simp [pushWords,Linear,falls]),post⟩

theorem increment {w m : ℕ} (f : ℕ → ℕ → ℕ) (s : NState) (one : s.mem 1=1)
    (link : balancedOracleProgram[s.pc]?=some (.add 16 16 1)) :
    MachinePath w m f s (s.put 16 (s.mem 16+1)) 1 := by
  have move : MachinePath w m f s ((OracleBlocks.Op.add 16 16 1).eval m f s) 1 :=
    fun ω a enc => block_step balancedOracleProgram ω m f s a (.add 16 16 1)
      (by intro i hi;change i<1 at hi;interval_cases i;exact link) enc (by simp [OracleBlocks.Op.Valid,Visible])
  simpa [OracleBlocks.Op.eval,one] using move

theorem pushQueried {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (lay : BucketLayout k m lam s) (tr : QueryTrace m s)
    (i j l r : ℕ) (ilo : i<22) (jlo : j<22) (vi : Visible i) (vj : Visible j)
    (left : s.mem i=l) (right : s.mem j=r) (span : l < r ∧ r ≤ m)
    (cap : 40+2*lam+4*m < 2^(w-1))
    (l1 : Linked s.pc [.write 1,.write i,.write j,.read 22])
    (l2 : Linked (s.pc+4) (pushWords i j 22))
    (l3 : balancedOracleProgram[s.pc+13]?=some (.add 16 16 1)) :
    ∃ t, MachinePath w m f s t 14 ∧ t.pc=s.pc+14 ∧ QueryTrace m t ∧
      t.mem 16=s.mem 16+1 ∧
      (∀ x, x<32 → x≠16 → x≠22 → x≠25 → x≠26 → x≠27 → t.mem x=s.mem x) ∧
      ∀ x, 32 ≤ x → t.mem x=pushImage s.mem lam m l r (f l r) x := by
  have one := lay.2.1
  have bw := Nat.pow_le_pow_right (by decide : 0<2) (show w-1 ≤ w by omega)
  let a := {s with pc:=s.pc+4,mem:=Function.update s.mem 22 (f l r),output:=s.output++[1,l,r],calls:=s.calls+1}
  obtain ⟨sr,ta⟩ := queryBlock (w:=w) f s i j l r vi vj one left right span (by omega) tr l1
  change MachinePath w m f s a 4 at sr
  have fa (z : ℕ) (hz : z≠22) : a.mem z=s.mem z := Function.update_of_ne hz _ _
  have la := layoutCongr lay (fun z hz => fa z (by simp at hz;omega))
  obtain ⟨b,sp,pcB,ob,ib,cb,fb,hb⟩ := linkedPush f a la i j 22 l r (f l r) (by omega) (by omega) (by decide)
    vi vj (by unfold Visible;decide) ((fa _ (by omega)).trans left) ((fa _ (by omega)).trans right)
    (by simp [a]) span (H.2.2.2.2.1 l r span.1 span.2) cap l2
  have countB : b.mem 16=s.mem 16 := (fb 16 (by decide) (by decide) (by decide) (by decide)).trans (fa _ (by decide))
  have oneB : b.mem 1=1 := (fb 1 (by decide) (by decide) (by decide) (by decide)).trans ((fa _ (by decide)).trans one)
  let t := b.put 16 (b.mem 16+1)
  have st : MachinePath w m f b t 1 := increment f b oneB (by
    rw [pcB];change balancedOracleProgram[s.pc+4+9]?=_;exact l3)
  have qt : QueryTrace m t := queryCongr ta ob ib cb
  refine ⟨t,pathTrans (pathTrans sr sp) st,?_,qt,?_,?_,?_⟩
  · change b.pc+1=s.pc+14
    rw [pcB]
  · simp [t,NState.put,countB]
  · intro x xl x16 x22 x25 x26 x27
    exact (Function.update_of_ne x16 _ _).trans ((fb x xl x25 x26 x27).trans (fa x x22))
  · intro x hx
    refine (Function.update_of_ne (show x ≠ 16 by omega) _ _).trans ((hb x hx).trans ?_)
    exact pushHighCongr (fun i hi => fa i (by omega)) _ _ _ _ _ _ hx

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def imagePieces (lam m : ℕ) (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (P : List Seg) : ℕ → ℕ :=
  P.foldl (fun u I => pushImage u lam m I.1 I.2 (wt f I)) M

def preserved (s t : NState) : Prop :=
  ∀ x, x<32 → x≠16 → x≠22 → x≠25 → x≠26 → x≠27 → t.mem x=s.mem x

theorem optional122 {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (lay : BucketLayout k m lam s) (tr : QueryTrace m s) (cap : 40+2*lam+4*m < 2^(w-1))
    (l r : ℕ) (left : s.mem 2=l) (right : s.mem 4=r) (rm : r ≤ m)
    (pc : s.pc=if l < r then 122 else 121) :
    ∃ t n, MachinePath w m f s t n ∧ n ≤ 15 ∧ t.pc=136 ∧ QueryTrace m t ∧
      t.mem 16=s.mem 16+(keepPiece l r).length ∧ preserved s t ∧
      ∀ x, 32 ≤ x → t.mem x=imagePieces lam m f s.mem (keepPiece l r) x := by
  by_cases lt : l < r
  · have here : s.pc=122 := by simpa [lt] using pc
    obtain ⟨a,stepA,pcA,trA,sizeA,low,heap⟩ := pushQueried f H s lay tr 2 4 l r (by decide) (by decide)
      (by unfold Visible;decide) (by unfold Visible;decide) left right ⟨lt,rm⟩ cap
      (by rw [here];simp only [Linked];decide) (by rw [here];simp only [pushWords,Linked];decide)
      (by rw [here];rfl)
    refine ⟨a,14,stepA,by decide,by rw [pcA,here],trA,?_,low,?_⟩
    · simpa [keepPiece,lt] using sizeA
    · simpa [keepPiece,lt,imagePieces] using heap
  · have here : s.pc=121 := by simpa [lt] using pc
    have path := jumps (w:=w) (m:=m) (f:=f) s 136 (by rw [here];rfl)
    exact ⟨_,1,path,by decide,rfl,tr,by simp [keepPiece,lt],fun _ _ _ _ _ _ _ => rfl,
      by simp [keepPiece,lt,imagePieces]⟩

theorem optional148 {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (lay : BucketLayout k m lam s) (tr : QueryTrace m s) (cap : 40+2*lam+4*m < 2^(w-1))
    (l r : ℕ) (left : s.mem 3=l) (right : s.mem 21=r) (rm : r ≤ m)
    (pc : s.pc=if l < r then 148 else 147) :
    ∃ t n, MachinePath w m f s t n ∧ n ≤ 15 ∧ t.pc=106 ∧ QueryTrace m t ∧
      t.mem 16=s.mem 16+(keepPiece l r).length ∧ preserved s t ∧
      ∀ x, 32 ≤ x → t.mem x=imagePieces lam m f s.mem (keepPiece l r) x := by
  by_cases lt : l < r
  · have here : s.pc=148 := by simpa [lt] using pc
    obtain ⟨a,stepA,pcA,trA,sizeA,low,heap⟩ := pushQueried f H s lay tr 3 21 l r (by decide) (by decide)
      (by unfold Visible;decide) (by unfold Visible;decide) left right ⟨lt,rm⟩ cap
      (by rw [here];simp only [Linked];decide) (by rw [here];simp only [pushWords,Linked];decide)
      (by rw [here];rfl)
    have at162 : a.pc=162 := by rw [pcA,here]
    have jmp := jumps (w:=w) (m:=m) (f:=f) a 106 (by rw [at162];rfl)
    refine ⟨_,15,pathTrans stepA jmp,by decide,rfl,trA,?_,low,?_⟩
    · simpa [keepPiece,lt] using sizeA
    · simpa [keepPiece,lt,imagePieces] using heap
  · have here : s.pc=147 := by simpa [lt] using pc
    have path := jumps (w:=w) (m:=m) (f:=f) s 106 (by rw [here];rfl)
    exact ⟨_,1,path,by decide,rfl,tr,by simp [keepPiece,lt],fun _ _ _ _ _ _ _ => rfl,
      by simp [keepPiece,lt,imagePieces]⟩
end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false

theorem singlePush {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (lay : BucketLayout k m lam s) (tr : QueryTrace m s) (cap : 40+2*lam+4*m < 2^(w-1))
    (p r : ℕ) (ends : 0 < p ∧ p ≤ r ∧ r ≤ m) (pc : s.pc=136)
    (left : s.mem 4=p-1) (right : s.mem 3=p) (endreg : s.mem 21=r) :
    ∃ t, MachinePath w m f s t 11 ∧ t.pc=(if p < r then 148 else 147) ∧ QueryTrace m t ∧
      t.mem 16=s.mem 16 ∧ preserved s t ∧
      ∀ x, 32 ≤ x → t.mem x=imagePieces lam m f s.mem [(p-1,p)] x := by
  obtain ⟨a,stepA,pcA,oa,ia,ca,low,heap⟩ := linkedPush f s lay 4 3 0 (p-1) p 0 (by decide) (by decide) (by decide)
    (by unfold Visible;decide) (by unfold Visible;decide) (by unfold Visible;decide)
    left right lay.1 ⟨by omega,by omega⟩ (by omega) cap (by rw [pc];simp only [pushWords,Linked];decide)
  have here : a.pc=145 := by rw [pcA,pc]
  have at3 := (low 3 (by decide) (by decide) (by decide) (by decide)).trans right
  have at21 := (low 21 (by decide) (by decide) (by decide) (by decide)).trans endreg
  have branch := branches (w:=w) (m:=m) (f:=f) a 3 21 148 (by rw [here];rfl) (by rw [here];rfl)
    (by unfold Visible;decide) (by unfold Visible;decide) (by omega) (by omega)
  have qz := H.2.2.2.2.2 (p-1) (by omega)
  rw [show p-1+1=p by omega] at qz
  refine ⟨_,pathTrans stepA branch,by simp [at3,at21,here],queryCongr tr oa ia ca,
    low 16 (by decide) (by decide) (by decide) (by decide),
    fun x hx _ _ a b c => low x hx a b c,?_⟩
  simpa [imagePieces,wt,qz] using heap

theorem preservedLayout {s t : NState} {k m lam} (keep : preserved s t) (lay : BucketLayout k m lam s) :
    BucketLayout k m lam t := by
  exact layoutCongr lay (fun i hi => by simp at hi;exact keep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem imageHighCongr {M M' : ℕ → ℕ} {lam m : ℕ} {f : ℕ → ℕ → ℕ} (e : ∀ i, 32 ≤ i → M i=M' i)
    (pieces : List Seg) : ∀ x, 32 ≤ x → imagePieces lam m f M pieces x=imagePieces lam m f M' pieces x := by
  induction pieces generalizing M M' with
  | nil => exact e
  | cons i pieces ih =>
    exact ih (fun x hx => pushHighCongr e lam m i.1 i.2 (wt f i) x hx)

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem fragmentNative {w k m lam : ℕ} (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) (s : NState)
    (lay : BucketLayout k m lam s) (tr : QueryTrace m s) (cap : 40+2*lam+4*m < 2^(w-1))
    (l r p : ℕ) (ends : l < p ∧ p ≤ r ∧ r ≤ m) (pc : s.pc=110)
    (head : s.mem 14=l+1) (right : s.mem (rightBase lam+(l+1))=r)
    (pivot : s.mem (pivotBase lam m+(l+1))=p) :
    let pieces := keepPiece l (p-1) ++ [(p-1,p)] ++ keepPiece p r
    ∃ t n, MachinePath w m f s t n ∧ n ≤ 52 ∧ t.pc=106 ∧ BucketLayout k m lam t ∧ QueryTrace m t ∧
      t.mem 12=s.mem 12 ∧ t.mem 13=s.mem 13 ∧ t.mem 14=s.mem (nextBase lam m+(l+1)) ∧
      t.mem 16+1=s.mem 16+pieces.length ∧
      ∀ x, 32 ≤ x → t.mem x=imagePieces lam m f s.mem pieces x := by
  obtain ⟨a,stepA,pcA,a14,a2,a21,a3,a4,oa,ia,ca,fa⟩ := lowerRead f s lay l r p ends pc head right pivot cap
  have layoutA := layoutCongr lay (fun i hi => by
    simp at hi
    exact fa i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have traceA := queryCongr tr oa ia ca
  obtain ⟨b,nb,sb,cb,pcB,trB,szB,fb,hb⟩ := optional122 f H a layoutA traceA cap l (p-1) a2 a4 (by omega) pcA
  have layoutB := preservedLayout fb layoutA
  have b3 : b.mem 3=p := (fb 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a3
  have b4 : b.mem 4=p-1 := (fb 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a4
  have b21 : b.mem 21=r := (fb 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a21
  obtain ⟨c,sc,pcC,trC,szC,fc,hc⟩ := singlePush f H b layoutB trB cap p r (by omega) pcB b4 b3 b21
  have layoutC := preservedLayout fc layoutB
  have c3 := (fc 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b3
  have c21 := (fc 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b21
  obtain ⟨t,nt,st,ct,pcT,trT,szT,ft,ht⟩ := optional148 f H c layoutC trC cap p r c3 c21 ends.2.2 pcC
  have frame (i : ℕ) (h : i<32 ∧ i≠16 ∧ i≠22 ∧ i≠25 ∧ i≠26 ∧ i≠27) : t.mem i=a.mem i := by
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
    exact (ft i h0 h1 h2 h3 h4 h5).trans ((fc i h0 h1 h2 h3 h4 h5).trans (fb i h0 h1 h2 h3 h4 h5))
  have a16 := fa 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,_,pathTrans (pathTrans (pathTrans stepA sb) sc) st,by omega,pcT,preservedLayout ft layoutC,trT,
    (frame 12 (by decide)).trans (fa 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    (frame 13 (by decide)).trans (fa 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    (frame 14 (by decide)).trans a14,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil];omega
  · intro x hx
    have eA : ∀ i, 32 ≤ i → a.mem i=s.mem i := fun i h => fa i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have eB (i : ℕ) (hi : 32 ≤ i) := (hb i hi).trans (imageHighCongr eA (keepPiece l (p-1)) i hi)
    have eC (i : ℕ) (hi : 32 ≤ i) := (hc i hi).trans (imageHighCongr eB [(p-1,p)] i hi)
    exact (ht x hx).trans (by simpa only [imagePieces,List.foldl_append] using imageHighCongr eC (keepPiece p r) x hx)

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement

variable {w k m lam : ℕ} {f : ℕ → ℕ → ℕ}

def Realizes (w k m lam : ℕ) (f : ℕ → ℕ → ℕ) (a b : Cursor) (charge : ℕ) :=
  ∀ (s : NState) (ω : ℕ → BitVec w) (x : Config w × ℕ), MachineRep k m lam f s a → Encodes x s →
    ∃ (ticks : ℕ) (t : NState), ticks ≤ charge * costUnit m ∧
      Encodes ((oStep balancedOracleProgram ω m f)^[ticks] x) t ∧ MachineRep k m lam f t b

theorem realizes_path {a b : Cursor} {charge : ℕ} (h : ∀ s, MachineRep k m lam f s a →
    ∃ t n, MachinePath w m f s t n ∧ n ≤ charge*costUnit m ∧ MachineRep k m lam f t b) :
    Realizes w k m lam f a b charge := by
  intro s ω x r enc
  obtain ⟨t,n,p,bound,rep⟩ := h s r
  exact ⟨n,t,bound,(p ω x enc).1,rep⟩

theorem chain_nil {M R N m p} (h : BucketChain M R N m p []) : p=0 := by cases h; rfl

theorem entry_move (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (B : Bins) (g : Good m lam f (Cursor.level v B).view) :
    Realizes w k m lam f (.level v B)
      (if k < (B v).length then .report v (B v) [] B else .grow v (B v) [] B) (k+2) := by
  apply realizes_path
  intro s rep
  obtain ⟨t,n,p,b,h⟩ := enterLevel f inp s B g rep cap
  exact ⟨t,n,p,b,by split_ifs at h ⊢ <;> assumption⟩

theorem stop_move (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (T H : List Seg) (B : Bins) (g : Good m lam f (Cursor.grow v T H B).view)
    (big : k < T.length + H.length) :
    Realizes w k m lam f (.grow v T H B) (.report v T H B) 1 := by
  apply realizes_path
  intro s rep
  obtain ⟨pc,cnt,st⟩ := rep.specific
  have nine := rep.layout.2.2.1
  have count := viewCount g
  change (T++H++descendingBuckets B v).length ≤ m at count
  simp only [List.length_append] at count
  have hp := branches (w:=w) (m:=m) (f:=f) s 9 15 163 (by rw [pc];rfl) (by rw [pc];rfl)
    (by unfold Visible; decide) (by unfold Visible; decide) (by have := inp.2.1;omega) (by omega)
  have jump : s.mem 9 < s.mem 15 := by omega
  rw [if_pos jump] at hp
  exact ⟨_,2,hp,by unfold costUnit;omega,rep.layout,rep.trace,rep.value,rep.total,rfl,stackCongr st (fun _ _ => rfl) rfl rfl⟩

theorem finish_move (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (H : List Seg) (B : Bins) (small : H.length ≤ k) :
    Realizes w k m lam f (.grow (v+1) [] H B) (.lower (v+1) H B) 1 := by
  apply realizes_path
  intro s rep
  obtain ⟨pc,cnt,st⟩ := rep.specific
  simp only [List.length_nil,Nat.zero_add] at cnt
  have nine := rep.layout.2.2.1
  have zero := rep.layout.1
  have null := chain_nil st.todoChain
  have hp := branches (w:=w) (m:=m) (f:=f) s 9 15 163 (by rw [pc];rfl) (by rw [pc];rfl)
    (by unfold Visible; decide) (by unfold Visible; decide) (by have := inp.2.1;omega) (by have := inp.2.1;omega)
  have keep : ¬ s.mem 9 < s.mem 15 := by omega
  rw [if_neg keep,pc] at hp
  let t := {s with pc:=48}
  have hq := branches (w:=w) (m:=m) (f:=f) t 0 13 51 rfl rfl (by unfold Visible; decide) (by unfold Visible; decide)
    (by change s.mem 0 < _;omega) (by change s.mem 13 < _;omega)
  have skip : ¬ t.mem 0 < t.mem 13 := by change ¬s.mem 0<s.mem 13;omega
  rw [if_neg skip] at hq
  have hr := jumps (w:=w) (m:=m) (f:=f) {s with pc:=50} 106 rfl
  exact ⟨_,5,pathTrans (pathTrans hp hq) hr,by unfold costUnit;omega,rep.layout,rep.trace,
    rep.value,rep.total,rfl,stackCongr st (fun _ _ => rfl) rfl rfl⟩

theorem descend_move (cap : 40+2*lam+4*m < 2^(w-1)) (v : ℕ) (B : Bins) :
    Realizes w k m lam f (.lower (v+1) [] B) (.level v B) 1 := by
  apply realizes_path
  intro s rep
  obtain ⟨pc,st⟩ := rep.specific
  obtain ⟨z,o,k9,m10,l11,R,N,A,C⟩ := rep.layout
  have null := chain_nil st.heldChain
  have hp := branches (w:=w) (m:=m) (f:=f) s 0 14 110 (by rw [pc];rfl) (by rw [pc];rfl)
    (by unfold Visible; decide) (by unfold Visible; decide) (by omega) (by omega)
  rw [if_neg (by omega),pc] at hp
  let a := {s with pc:=108}
  let t := BProc m f a bb108
  have value : s.mem 12 = v+1 := rep.value
  have hq : MachinePath w m f a t 2 := path108 rfl (by
    simp [AllValid,bb108,OracleBlocks.Op.Valid,Visible,a,value,o])
  have fr (i : ℕ) (hi : i≠12) : t.mem i=s.mem i := by
    simp [t,BProc,bb108,OracleBlocks.Op.eval,NState.put,a,Function.update_of_ne hi]
  have eqv : t.mem 12 = v := by simp [t,BProc,bb108,OracleBlocks.Op.eval,NState.put,a,value,o]
  have fixed := layoutCongr rep.layout (fun i hi => fr i (by simp at hi;omega))
  have tr : QueryTrace m t := rep.trace
  have sz : t.mem 16 = (Cursor.level v B).view.entries.length := by
    rw [fr 16 (by decide),rep.total]
    simp [Cursor.view,View.entries,descendingBuckets]
  have bins : BucketState m lam t (v+1) B := by
    intro j hj
    rw [fr (32+j) (by omega)]
    exact chainCongr (st.buckets j hj) (fun I _ => ⟨fr _ (by dsimp only [rightBase];omega),fr _ (by dsimp only [nextBase,rightBase];omega)⟩)
  exact ⟨t,4,pathTrans hp hq,by unfold costUnit;omega,fixed,tr,eqv,sz,rfl,bins⟩

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement

variable {w k m lam : ℕ} {f : ℕ → ℕ → ℕ}

theorem chain_uncons {M R N m j I L} (c : BucketChain M R N m j (I::L)) :
    j=I.1+1 ∧ I.1 < I.2 ∧ I.2 ≤ m ∧ M (R+(I.1+1))=I.2 ∧ BucketChain M R N m (M (N+(I.1+1))) L := by
  cases c with | cons a b c d => exact ⟨rfl,a,b,c,d⟩

structure AfterProbe (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (s t : NState) (I : Seg) : Prop where
  nextPC : t.pc=if canSplit m f I then 84 else 100
  layout : BucketLayout k m lam t
  trace : QueryTrace m t
  pivotReg : t.mem 3=pivot m f I
  curReg : t.mem 24=I.1+1
  endReg : t.mem 21=I.2
  todoReg : t.mem 13=s.mem (nextBase lam m+(I.1+1))
  heldReg : t.mem 14=s.mem 14
  weightReg : t.mem 12=s.mem 12
  countReg : t.mem 15=s.mem 15
  totalReg : t.mem 16=s.mem 16
  heap : ∀ i, 32 ≤ i → t.mem i=s.mem i

theorem probe (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (I : Seg) (T H : List Seg) (B : Bins) (s : NState)
    (good : Good m lam f (Cursor.grow v (I::T) H B).view) (rep : MachineRep k m lam f s (.grow v (I::T) H B))
    (small : (I::T).length + H.length ≤ k) (ω : ℕ → BitVec w) (x : Config w × ℕ) (enc : Encodes x s) :
    ∃ (n : ℕ) (t : NState), n ≤ 24+12*Nat.clog 2 m ∧ Encodes ((oStep balancedOracleProgram ω m f)^[n] x) t ∧
      AfterProbe k m lam f s t I := by
  obtain ⟨pc,cnt,st⟩ := rep.specific
  obtain ⟨head,hl,hr,right,tail⟩ := chain_uncons st.todoChain
  have nine := rep.layout.2.2.1
  have zero := rep.layout.1
  have one := rep.layout.2.1
  have peak := rep.value.trans (good.top I (by simp [Cursor.view])).symm
  have klt := inp.2.1
  have p1 := branches (w:=w) (m:=m) (f:=f) s 9 15 163 (by rw [pc];rfl) (by rw [pc];rfl)
    (by unfold Visible;decide) (by unfold Visible;decide) (by omega) (by omega)
  rw [if_neg (by omega),pc] at p1
  let a := {s with pc:=48}
  have p2 := branches (w:=w) (m:=m) (f:=f) a 0 13 51 rfl rfl
    (by unfold Visible;decide) (by unfold Visible;decide)
    (by change s.mem 0 < _;omega) (by change s.mem 13 < _;omega)
  rw [if_pos (show a.mem 0<a.mem 13 by change s.mem 0 < s.mem 13;omega)] at p2
  let b := {s with pc:=51}
  obtain ⟨c,p3,pc60,r24,r13,r21,r2,r3,r4,r5,oc,ic,cc,fr⟩ := takeTop f b rep.layout cap I.1 I.2 hl hr rfl head peak right
  have ctrace := queryCongr (s:=b) rep.trace oc ic cc
  have f0 : c.mem 0 = 0 := (fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero
  have f1 : c.mem 1 = 1 := (fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans one
  have f12 : c.mem 12 = f I.1 I.2 := (fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans peak
  have p123 : MachinePath w m f s c 13 := pathTrans (pathTrans p1 p2) p3
  obtain ⟨ed,_⟩ := p123 ω x enc
  obtain ⟨np,d,ep,_,bound,pc75,pivot3,_,fd,dt⟩ := currentPivot c inp cap _ _ hl hr pc60 ctrace f0 f1 r2 r3 r4 r5 ω _ ed
  obtain ⟨lg,pg,_,_⟩ := pivot_spec inp I ⟨hl,hr⟩
  obtain ⟨t,nb,branch,bb,pcm,trace,ft⟩ := splitDecision f inp d _ _ _ lg pg hr pc75
    ((fd _ (by decide) (by decide)).trans f1) ((fd _ (by decide) (by decide)).trans f12) pivot3
    ((fd _ (by decide) (by decide)).trans r21) dt cap
  have finalEnc := (branch ω _ ep).1
  have same (i : ℕ) (h2 : i≠2) (h3 : i≠3) (h4 : i≠4) (h5 : i≠5) (h13 : i≠13)
      (h21 : i≠21) (h22 : i≠22) (h24 : i≠24) (h25 : i≠25) : t.mem i=s.mem i :=
    (ft _ h22).trans ((fd _ h3 h4).trans (fr _ h2 h3 h4 h5 h13 h21 h24 h25))
  have layout := layoutCongr rep.layout (fun i hi => by apply same <;> simp at hi <;> omega)
  refine ⟨nb+(np+13),t,by omega,?_,pcm,layout,trace,(ft _ (by decide)).trans pivot3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [Function.iterate_add_apply,Function.iterate_add_apply]
  · exact (ft _ (by decide)).trans ((fd _ (by decide) (by decide)).trans r24)
  · exact (ft _ (by decide)).trans ((fd _ (by decide) (by decide)).trans r21)
  · exact (ft _ (by decide)).trans ((fd _ (by decide) (by decide)).trans r13)
  all_goals first | (apply same <;> decide) | (intro i hi; apply same <;> omega)

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement

variable {w k m lam : ℕ} {f : ℕ → ℕ → ℕ}

theorem old_chains {s t : NState} {I : Seg} {T H : List Seg} {v : ℕ} {B : Bins}
    (st : Stacks m lam f s v (I::T) H B)
    (hb : ∀ j<v, t.mem (32+j)=s.mem (32+j))
    (hf : ∀ J∈(T++H)++descendingBuckets B v,
      t.mem (rightBase lam+(J.1+1))=s.mem (rightBase lam+(J.1+1)) ∧
      t.mem (nextBase lam m+(J.1+1))=s.mem (nextBase lam m+(J.1+1)) ∧
      t.mem (pivotBase lam m+(J.1+1))=s.mem (pivotBase lam m+(J.1+1))) :
    ChainAt m lam t (s.mem (nextBase lam m+(I.1+1))) T ∧ ChainAt m lam t (s.mem 14) H ∧
    HoldsPivots m lam f t H ∧ BucketState m lam t v B := by
  have transfer {L ptr} (c : ChainAt m lam s ptr L) (sub : ∀ J∈L, J∈(T++H)++descendingBuckets B v) :
      ChainAt m lam t ptr L := by
    apply chainCongr c
    intro J hj; have field := hf J (sub _ hj);exact ⟨field.1,field.2.1⟩
  have subH : ∀ J∈H, J∈(T++H)++descendingBuckets B v := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  refine ⟨transfer (chain_uncons st.todoChain).2.2.2.2 (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)),
    transfer st.heldChain subH,fun J h => ((hf J (subH J h)).2.2).trans (st.pivots J h),?_⟩
  intro j hj; rw [hb j hj]; exact transfer (st.buckets j hj) (fun _ h => List.mem_append_right _ (bucketInLower hj h))

theorem pivot_prefix (inp : IsBMRDInput k m lam f) (I : Seg) (val : validSeg m I) :
    pivot m f (I.1,pivot m f I)=pivot m f I := by
  obtain ⟨hl,hr,hit,least⟩ := pivot_spec inp I val
  obtain ⟨lo,hi,reaches,_⟩ := pivot_spec inp (I.1,pivot m f I) ⟨hl,hr.trans val.2⟩
  change pivot m f (I.1,pivot m f I) ≤ pivot m f I at hi
  apply le_antisymm hi
  by_contra! h
  have fall := least _ lo h
  change f I.1 (pivot m f (I.1,pivot m f I))=f I.1 (pivot m f I) at reaches
  omega

theorem hold_move (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (I : Seg) (T H : List Seg) (B : Bins) (good : Good m lam f (Cursor.grow v (I::T) H B).view)
    (small : (I::T).length+H.length ≤ k) (no : ¬canSplit m f I) :
    Realizes w k m lam f (.grow v (I::T) H B) (.grow v T (I::H) B) 1 := by
  intro s ω x rep enc
  obtain ⟨n,d,bound,ed,a⟩ := probe inp cap v I T H B s good rep small ω x enc
  obtain ⟨_,cnt,st⟩ := rep.specific
  obtain ⟨_,hl,hr,right,tail⟩ := chain_uncons st.todoChain
  let p := pivot m f I
  obtain ⟨lo,hi,_,_⟩ := pivot_spec inp I ⟨hl,hr⟩
  have bounds : I.1 < p ∧ p ≤ m := ⟨lo,hi.trans hr⟩
  obtain ⟨t,path,pc,layout,val,act,held,count,total,out,ins,calls,heap⟩ :=
    install100 f d (by simpa only [if_neg no] using a.nextPC) a.layout cap I.1 I.2 p _ _ ⟨lo,hi,hr⟩
      a.pivotReg a.todoReg a.heldReg a.endReg a.curReg
  have hv : v≤lam := good.bound
  have part := growPart good
  have fields (J) (hj : J∈(T++H)++descendingBuckets B v) := part.1 J (.tail _ hj)
  have imgs (i) (hi : 32 ≤ i) := heap i hi
  have rightEq (q : ℕ) (hq : q < m) : t.mem (rightBase lam+(q+1))=s.mem (rightBase lam+(q+1)) := by
    rw [imgs _ (by dsimp only [rightBase];omega),patch100_right _ _ _ _ _ _ bounds q hq,a.heap _ (by dsimp only [rightBase];omega)]
  have nextEq (q : ℕ) (hq : q < m) : t.mem (nextBase lam m+(q+1))=if q=I.1 then s.mem 14 else s.mem (nextBase lam m+(q+1)) := by
    rw [imgs _ (by dsimp only [nextBase,rightBase];omega),patch100_next _ _ _ _ _ _ bounds q hq,a.heap _ (by dsimp only [nextBase,rightBase];omega)]
  have pivEq (q : ℕ) (hq : q < m) : t.mem (pivotBase lam m+(q+1))=if q=I.1 then p else s.mem (pivotBase lam m+(q+1)) := by
    rw [imgs _ (by dsimp only [pivotBase,nextBase,rightBase];omega),patch100_pivot _ _ _ _ _ _ bounds q hq,a.heap _ (by dsimp only [pivotBase,nextBase,rightBase];omega)]
  have bucketEq (j) (hj : j<v) : t.mem (32+j)=s.mem (32+j) := by
    rw [imgs _ (by omega),patch100_bucket _ _ _ _ _ _ bounds j (by omega),a.heap _ (by omega)]
  obtain ⟨todo,old,pivs,bins⟩ := old_chains st bucketEq (fun J hj => by
    have cell := fields J hj
    have jm := lt_of_lt_of_le cell.1 cell.2
    have ne := outside part J hj (x:=I.1) le_rfl hl
    exact ⟨rightEq _ jm, by simpa [ne] using nextEq _ jm,by simpa [ne] using pivEq _ jm⟩)
  have first : ChainAt m lam t (I.1+1) (I::H) := by
    apply BucketChain.cons hl hr ((rightEq _ (hl.trans_le hr)).trans right)
    simpa [ChainAt,nextEq _ (hl.trans_le hr)] using old
  have newRep : MachineRep k m lam f t (.grow v T (I::H) B) := by
    refine ⟨layout,queryCongr a.trace out ins calls,val.trans (a.weightReg.trans rep.value),?_,pc,?_,act ▸ todo,held ▸ first,?_,bins⟩
    · rw [total,a.totalReg,rep.total];simp [Cursor.view,View.entries];omega
    · rw [count,a.countReg,cnt];simp;omega
    · exact List.forall_mem_cons.mpr ⟨by simpa using pivEq I.1 (hl.trans_le hr),pivs⟩
  exact ⟨6+n,t,by unfold costUnit;omega,by rw [Function.iterate_add_apply];exact (path ω _ ed).1,newRep⟩

theorem split_move (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (I : Seg) (T H : List Seg) (B : Bins) (good : Good m lam f (Cursor.grow v (I::T) H B).view)
    (small : (I::T).length+H.length ≤ k) (yes : canSplit m f I) :
    Realizes w k m lam f (.grow v (I::T) H B) (.grow v ((pivot m f I,I.2)::T) ((I.1,pivot m f I)::H) B) 1 := by
  intro s ω x rep enc
  obtain ⟨n,d,bound,ed,a⟩ := probe inp cap v I T H B s good rep small ω x enc
  obtain ⟨_,cnt,st⟩ := rep.specific
  obtain ⟨_,hl,hr,right,tail⟩ := chain_uncons st.todoChain
  let p := pivot m f I
  obtain ⟨lo,hi,_,_⟩ := pivot_spec inp I ⟨hl,hr⟩
  have bounds : I.1 < p ∧ p < I.2 ∧ I.2 ≤ m := ⟨lo,yes.1,hr⟩
  obtain ⟨t,path,pc,layout,val,act,held,count,total,out,ins,calls,heap⟩ :=
    install84 f d (by simpa only [if_pos yes] using a.nextPC) a.layout cap I.1 I.2 p _ _ bounds
      a.pivotReg a.todoReg a.heldReg a.endReg a.curReg
  have hv : v≤lam := good.bound
  have part := growPart good
  have fields (J) (hj : J∈(T++H)++descendingBuckets B v) := part.1 J (.tail _ hj)
  have rightEq (q : ℕ) (hq : q < m) : t.mem (rightBase lam+(q+1))=
      if q=I.1 then p else if q=p then I.2 else s.mem (rightBase lam+(q+1)) := by
    rw [heap _ (by dsimp only [rightBase];omega),patch84_right _ _ _ _ _ _ _ _ bounds q hq,a.heap _ (by dsimp only [rightBase];omega)]
  have nextEq (q : ℕ) (hq : q < m) : t.mem (nextBase lam m+(q+1))=
      if q=I.1 then s.mem 14 else if q=p then s.mem (nextBase lam m+(I.1+1)) else s.mem (nextBase lam m+(q+1)) := by
    rw [heap _ (by dsimp only [nextBase,rightBase];omega),patch84_next _ _ _ _ _ _ _ _ bounds q hq,a.heap _ (by dsimp only [nextBase,rightBase];omega)]
  have pivEq (q : ℕ) (hq : q < m) : t.mem (pivotBase lam m+(q+1))=
      if q=I.1 then p else s.mem (pivotBase lam m+(q+1)) := by
    rw [heap _ (by dsimp only [pivotBase,nextBase,rightBase];omega),patch84_pivot _ _ _ _ _ _ _ _ bounds q hq,a.heap _ (by dsimp only [pivotBase,nextBase,rightBase];omega)]
  have bucketEq (j) (hj : j<v) : t.mem (32+j)=s.mem (32+j) := by
    rw [heap _ (by omega),patch84_bucket _ _ _ _ _ _ _ _ bounds j (by omega),a.heap _ (by omega)]
  obtain ⟨todo,old,pivs,bins⟩ := old_chains st bucketEq (fun J hj => by
    have cell := fields J hj
    have jm := lt_of_lt_of_le cell.1 cell.2
    have n1 := outside part J hj (x:=I.1) le_rfl hl
    have np := outside part J hj bounds.1.le bounds.2.1
    exact ⟨by simpa [n1,np] using rightEq _ jm, by simpa [n1,np] using nextEq _ jm,by simpa [n1] using pivEq _ jm⟩)
  have first : ChainAt m lam t (I.1+1) ((I.1,p)::H) := by
    apply BucketChain.cons lo (hi.trans hr) (by simp [rightEq _ (hl.trans_le hr),p])
    simpa [ChainAt,nextEq _ (hl.trans_le hr)] using old
  have hp : p < m := bounds.2.1.trans_le hr
  have np : p ≠ I.1 := bounds.1.ne.symm
  have suffixChain : ChainAt m lam t (p+1) ((p,I.2)::T) := by
    apply BucketChain.cons bounds.2.1 hr (by simp [rightEq _ hp,np])
    simpa [ChainAt,nextEq _ hp,np] using todo
  have newRep : MachineRep k m lam f t (.grow v ((p,I.2)::T) ((I.1,p)::H) B) := by
    refine ⟨layout,queryCongr a.trace out ins calls,val.trans (a.weightReg.trans rep.value),?_,pc,?_,act ▸ suffixChain,held ▸ first,?_,bins⟩
    · rw [total,a.totalReg,rep.total];simp [Cursor.view,View.entries];omega
    · rw [count,a.countReg,cnt];simp;omega
    · refine List.forall_mem_cons.mpr ⟨?_,pivs⟩
      change t.mem (pivotBase lam m+(I.1+1)) = pivot m f (I.1,p)
      rw [pivot_prefix inp I ⟨hl,hr⟩];simp [pivEq _ (hl.trans_le hr),p]
  exact ⟨16+n,t,by unfold costUnit;omega,by rw [Function.iterate_add_apply];exact (path ω _ ed).1,newRep⟩

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement

variable {w k m lam : ℕ} {f : ℕ → ℕ → ℕ}

theorem fold_preserves {top : ℕ} {held : List Seg} (ps : List Seg) (s t : NState) (B : Bins)
    (cap : top ≤ lam) (old : BucketState m lam s top B) (hH : ChainAt m lam s (s.mem 14) held)
    (cached : HoldsPivots m lam f s held) (hd : t.mem 14 = s.mem 14)
    (heap : ∀ i, 32 ≤ i → t.mem i=imagePieces lam m f s.mem ps i)
    (valid : ∀ I∈ps, validSeg m I ∧ wt f I < top)
    (freshH : ∀ J∈ps, ∀ I∈held, I.1≠J.1) (freshB : ∀ J∈ps, ∀ j<top, ∀ I∈B j, I.1≠J.1)
    (unique : ps.Pairwise (fun i j => i.1 ≠ j.1)) :
    BucketState m lam t top (insertPieces f B ps) ∧ ChainAt m lam t (t.mem 14) held ∧ HoldsPivots m lam f t held := by
  induction ps generalizing s B with
  | nil =>
    have pass {p L} (c : ChainAt m lam s p L) : ChainAt m lam t p L :=
      chainCongr c (fun I _ => ⟨heap _ (by dsimp only [rightBase];omega),heap _ (by dsimp only [nextBase,rightBase];omega)⟩)
    refine ⟨?_,hd ▸ pass hH,fun I hi => (heap _ (by dsimp only [pivotBase,nextBase,rightBase];omega)).trans (cached _ hi)⟩
    intro j hj; rw [heap (32+j) (by omega)]; exact pass (old j hj)
  | cons I rest ih =>
    let img := pushImage s.mem lam m I.1 I.2 (wt f I)
    let a : NState := {s with mem := Function.update img 14 (s.mem 14)}
    have im (j : ℕ) (hj : 32 ≤ j) : a.mem j = img j := Function.update_of_ne (by omega) _ _
    have head : a.mem 14=s.mem 14 := by simp [a]
    obtain ⟨vi,wi⟩ := valid I (.head _)
    obtain ⟨bins,chain,pivs⟩ := pushPreserves (s:=s) (t:=a) ⟨vi.1,vi.2,wi.le.trans cap⟩ wi cap im old hH cached head
      (freshH I (.head _)) (freshB I (.head _))
    refine ih a (addBin B (wt f I) I) bins chain pivs (hd.trans head.symm) ?_
      (fun J hj => valid _ (.tail _ hj)) (fun J hj => freshH _ (.tail _ hj)) ?_ (List.pairwise_cons.mp unique).2
    · intro j hj
      exact (heap j hj).trans (imageHighCongr im rest j hj).symm
    · intro J hJ j hj X hX
      by_cases eq : j = wt f I
      · subst j
        simp only [addBin,Function.update_self,List.mem_cons] at hX
        rcases hX with rfl|prior
        · exact (List.pairwise_cons.mp unique).1 _ hJ
        · exact freshB _ (.tail _ hJ) _ hj _ prior
      · simp only [addBin,Function.update_of_ne eq] at hX
        exact freshB _ (.tail _ hJ) _ hj _ hX

theorem fragment_move (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (I : Seg) (H : List Seg) (B : Bins) (good : Good m lam f (Cursor.lower (v+1) (I::H) B).view) :
    Realizes w k m lam f (.lower (v+1) (I::H) B) (.lower (v+1) H (insertPieces f B (smaller m f I))) 1 := by
  apply realizes_path
  intro s rep
  obtain ⟨pc,st⟩ := rep.specific
  obtain ⟨head,hl,hr,right,tail⟩ := chain_uncons st.heldChain
  let p := pivot m f I
  let ps := smaller m f I
  have cache := st.pivots I (.head _)
  obtain ⟨lo,hi,_,_⟩ := pivot_spec inp I ⟨hl,hr⟩
  have jump := branches (w:=w) (m:=m) (f:=f) s 0 14 110 (by rw [pc];rfl) (by rw [pc];rfl)
    (by unfold Visible;decide) (by unfold Visible;decide) (by rw [rep.layout.1];omega) (by omega)
  rw [if_pos (show s.mem 0 < s.mem 14 by rw [rep.layout.1,head];omega)] at jump
  let a := {s with pc:=110}
  obtain ⟨t,n,move,nb,endpc,layout,qt,weight,act,held,total,heap⟩ := fragmentNative f inp a rep.layout rep.trace cap
    _ _ p ⟨lo,hi,hr⟩ rfl head right cache
  let start : NState := {s with mem:=Function.update s.mem 14 (s.mem (nextBase lam m+(I.1+1)))}
  have sh : start.mem 14=s.mem (nextBase lam m+(I.1+1)) := by simp [start]
  have heapStart (j : ℕ) (hj : 32 ≤ j) : start.mem j = s.mem j := Function.update_of_ne (by omega) _ _
  have pass {ptr L} (c : ChainAt m lam s ptr L) : ChainAt m lam start ptr L :=
    chainCongr c (fun J _ => ⟨heapStart _ (by dsimp only [rightBase];omega),heapStart _ (by dsimp only [nextBase,rightBase];omega)⟩)
  have bkt : BucketState m lam start (v+1) B := by
    intro j hj;rw [heapStart (32+j) (by omega)];exact pass (st.buckets j hj)
  have pvs : HoldsPivots m lam f start H := fun J h => (heapStart _ (by dsimp only [pivotBase,nextBase,rightBase];omega)).trans (st.pivots J (.tail _ h))
  have val := good.top I (by simp [Cursor.view]);change wt f I=v+1 at val
  obtain ⟨pieces,_,covers⟩ := smaller_spec inp I ⟨hl,hr⟩ (by omega) (good.stable _ (.head _))
  have span (J : Seg) (h : J ∈ ps) : I.1 ≤ J.1 ∧ J.1 < I.2 := by
    have cell : J.1 ∈ cover ps := List.mem_flatMap.mpr ⟨J,h,memberCell le_rfl (pieces _ h).1.1⟩
    rw [show cover ps=cells I from covers] at cell
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp cell
    omega
  have part := lowerPart good
  have fresh (J : Seg) (h : J ∈ ps) (K : Seg) (hk : K ∈ H++descendingBuckets B (v+1)) : K.1≠J.1 :=
    outside part K hk (span _ h).1 (span _ h).2
  have unique : ps.Pairwise (fun i j => i.1 ≠ j.1) := by
    change (keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2).Pairwise _
    unfold keepPiece; split_ifs <;> simp <;> omega
  have wbound : v+1 ≤ lam := good.bound
  obtain ⟨bins,rest,cached⟩ := fold_preserves ps start t B wbound bkt (sh ▸ pass tail) pvs
    (held.trans sh.symm) (fun i hi => (heap i hi).trans (imageHighCongr heapStart ps i hi).symm)
    (fun J hj => ⟨(pieces J hj).1,(pieces J hj).2.trans_eq val⟩)
    (fun J hj K hk => fresh _ hj _ (List.mem_append_left _ hk))
    (fun J hj j h K hk => fresh _ hj _ (List.mem_append_right _ (bucketInLower h hk))) unique
  have pm := (insert_spec f (v+1) B ps good.buckets (fun J hj => (pieces J hj).2.trans_eq val)).1.length_eq
  have sz := rep.total
  change s.mem 16 = (I::(H++descendingBuckets B (v+1))).length at sz
  change t.mem 16+1 = s.mem 16+ps.length at total
  have size : t.mem 16 = (H++descendingBuckets (insertPieces f B ps) (v+1)).length := by
    simp only [List.length_append,List.length_cons] at sz pm ⊢;omega
  have empty : t.mem 13=0 := act.trans (chain_nil st.todoChain)
  exact ⟨t,2+n,pathTrans jump move,by unfold costUnit;omega,layout,qt,weight.trans rep.value,size,endpc,
    empty ▸ .nil,rest,cached,bins⟩

end DynApproxIdx.Main.NativeExec
end

section
namespace DynApproxIdx.Main.NativeSweep
open BalancedRefinement
theorem initial_entries (m : ℕ) (f : ℕ → ℕ → ℕ) : (initial m f).view.entries = [(0,m)] := by
  let F : Bins := fun j => if j = f 0 m then [(0,m)] else []
  have empty (v : ℕ) : descendingBuckets (fun _ => []) v = [] := by induction v <;> simp_all [descendingBuckets]
  have tails : descendingBuckets F (f 0 m) = [] :=
    (desc_congr _ (G:=fun _ => []) (fun j hj => if_neg (by omega))).trans (empty _)
  change (F (f 0 m) ++ []) ++ descendingBuckets F (f 0 m) = _
  simp [tails,F]


end DynApproxIdx.Main.NativeSweep
end

section
namespace DynApproxIdx.Main.NativeExec
open DynBrooks OracleBlocks NativeSweep BalancedRefinement

variable {w k m lam : ℕ} {f : ℕ → ℕ → ℕ}

theorem enough_width (hm : 2 ≤ m) (hl : 1 ≤ lam) (fits : 6*Nat.clog 2 (m+lam+3) ≤ w) :
    40+2*lam+4*m < 2^(w-1) := by
  let a := m+lam+3
  have large : 6 ≤ a := by dsimp [a];omega
  have bound : a ≤ 2^Nat.clog 2 a := Nat.le_pow_clog (by decide) a
  have logpos : 1 ≤ Nat.clog 2 a := by
    by_contra! h
    rw [show Nat.clog 2 a=0 by omega,pow_zero] at bound
    omega
  change 6*Nat.clog 2 a ≤ w at fits
  have lower : (2:ℕ)^(Nat.clog 2 a+4) ≤ 2^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at lower
  norm_num at lower
  dsimp [a] at bound lower
  omega

theorem trace_exec {a b n} (steps : ∀ {i j q}, Good m lam f i.view → Good m lam f j.view →
    Move k m f i j q → Realizes w k m lam f i j q)
    (trace : Trace k m lam f a b n) : Realizes w k m lam f a b n := by
  induction trace with
  | refl a =>
    intro s ω x rep enc
    exact ⟨0,s,by simp,enc,rep⟩
  | @step a b c q t good good' move tail ih =>
    intro s ω x rep enc
    obtain ⟨u,s',uBound,e',r'⟩ := steps good good' move s ω x rep enc
    obtain ⟨v,s'',vBound,e'',r''⟩ := ih s' ω _ r' e'
    refine ⟨u+v,s'',?_,?_,r''⟩
    · rw [Nat.add_mul];omega
    · rwa [Nat.add_comm,Function.iterate_add_apply]

theorem encodedNat {x : Config w × ℕ} {s : NState} (enc : Encodes x s) (i : ℕ)
    (vis : Visible i) (fits : s.mem i < 2^w) : (x.1.mem i).toNat = s.mem i := by
  rw [enc.2.2.2.2 i vis]; exact Nat.mod_eq_of_lt fits

theorem actualChain {R N p : ℕ} {x : Config w × ℕ} {s : NState} {L : List Seg}
    (enc : Encodes x s) (c : BucketChain s.mem R N m p L) (hr : 32 ≤ R) (hn : 32 ≤ N)
    (hm : m < 2^w) : BucketChain (fun i => (x.1.mem i).toNat) R N m p L := by
  induction c with
  | nil => exact .nil
  | @cons l r L lt le er tail ih =>
    apply BucketChain.cons lt le
    · rw [encodedNat enc _ (by unfold Visible;omega) (by omega),er]
    · rw [encodedNat enc _ (by unfold Visible;omega) (lt_of_le_of_lt (chainSmall tail) hm)]
      exact ih

theorem actual_output (inp : IsBMRDInput k m lam f) (cap : 40+2*lam+4*m < 2^(w-1))
    (v : ℕ) (T H : List Seg) (B : Bins) (s : NState) (x : Config w × ℕ) (ω : ℕ → BitVec w)
    (rep : MachineRep k m lam f s (.report v T H B)) (enc : Encodes x s)
    (good : Good m lam f (Cursor.report v T H B).view) :
    let L := H++T++descendingBuckets B v
    let a := (oStep balancedOracleProgram ω m f)^[10*L.length+8*v+12] x
    Halted balancedOracleProgram a.1 ∧ ∃ qs : List Seg,
      a.1.output = (qs.flatMap fun q => [1,q.1,q.2]) ++ [0,L.length] ++ (L.flatMap fun I => [I.1,I.2]) ++ [v] := by
  obtain ⟨pc,st⟩ := rep.specific
  obtain ⟨z,o,_,_,_,R,N,_,B32⟩ := rep.layout
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have capV : v ≤ lam := good.bound
  have vv : s.mem 12 = v := rep.value
  have baseR : 32 ≤ rightBase lam := by unfold rightBase;omega
  have baseN : 32 ≤ nextBase lam m := by dsimp only [nextBase,rightBase];omega
  have limitR : rightBase lam + m < 2^(w-1) := by dsimp only [rightBase];omega
  have limitN : nextBase lam m + m < 2^(w-1) := by dsimp only [nextBase,rightBase];omega
  have idx (i : ℕ) (hi : 32 ≤ i) : Visible i := by unfold Visible;omega
  have rv (i : ℕ) (h : Visible i) (bound : s.mem i < 2^w) := encodedNat enc i h bound
  have active := actualChain enc st.todoChain baseR baseN (by omega)
  have held := actualChain enc st.heldChain baseR baseN (by omega)
  have p13 := rv 13 (by unfold Visible;decide) (lt_of_le_of_lt (chainSmall st.todoChain) (by omega))
  have p14 := rv 14 (by unfold Visible;decide) (lt_of_le_of_lt (chainSmall st.heldChain) (by omega))
  rw [←p13] at active
  rw [←p14] at held
  have buckets (j : ℕ) (hj : j<v) := actualChain enc (st.buckets j hj) baseR baseN (by omega)
  have bkt (j : ℕ) (hj : j<v) : BucketChain (fun i => (x.1.mem i).toNat) (rightBase lam) (nextBase lam m) m
      (x.1.mem (32+j)).toNat (B j) := by
    rw [rv _ (idx _ (by omega)) (lt_of_le_of_lt (chainSmall (st.buckets j hj)) (by omega))];exact buckets j hj
  have nwords := viewCount good
  have rt := rep.total
  change s.mem 16 = (T++H++descendingBuckets B v).length at rt
  have nsize : (x.1.mem 16).toNat=(H++T++descendingBuckets B v).length := by
    rw [rv 16 (by unfold Visible;decide) (lt_of_le_of_lt (rep.total.trans_le nwords) (by omega)),rt]
    simp only [List.length_append];omega
  have report := balanced_bucket_report f ω x.1 x.2 _ _ _ v H T B (enc.1.trans pc)
    ((rv 0 (by unfold Visible;decide) (by omega)).trans z) ((rv 1 (by unfold Visible;decide) (by omega)).trans o)
    ((rv 17 (by unfold Visible;decide) (by omega)).trans R) ((rv 18 (by unfold Visible;decide) (by omega)).trans N)
    ((rv 20 (by unfold Visible;decide) (by omega)).trans B32) ((rv 12 (by unfold Visible;decide) (by omega)).trans vv)
    baseR baseN (by decide) limitR limitN (by omega) held active bkt nsize
  obtain ⟨halt,_,_,_,out⟩ := report
  obtain ⟨_,qs,oq,_,_⟩ := rep.trace
  exact ⟨halt,qs,by rw [out,enc.2.2.1,oq]⟩

theorem complete_execution (inp : IsBMRDInput k m lam f) (ω : ℕ → BitVec w)
    (cap : 40+2*lam+4*m < 2^(w-1))
    (steps : ∀ {i j q}, Good m lam f i.view → Good m lam f j.view → Move k m f i j q → Realizes w k m lam f i j q)
    (v : ℕ) (T H : List Seg) (B : Bins) (n : ℕ)
    (p : Trace k m lam f (initial m f) (.report v T H B) n)
    (good : Good m lam f (Cursor.report v T H B).view) :
    let L := H++T++descendingBuckets B v
    ∃ (t : ℕ) (qs : List Seg), t ≤ 30+n*(120+12*Nat.clog 2 m)+(10*L.length+8*v+12) ∧
      Halted balancedOracleProgram (oRun balancedOracleProgram ω k m lam f t).1 ∧
      (oRun balancedOracleProgram ω k m lam f t).1.output =
        (qs.flatMap fun q => [1,q.1,q.2]) ++ [0,L.length] ++ (L.flatMap fun I => [I.1,I.2]) ++ [v] := by
  obtain ⟨s,start,pc,value,total,lay,tr,bins⟩ := startBuckets f inp (w:=w) (by omega)
  have rep : MachineRep k m lam f s (initial m f) := ⟨lay,tr,value,by rw [initial_entries]; exact total,pc,bins⟩
  let x : Config w × ℕ := (initConfig w [k,m,lam],0)
  have enc : Encodes x (initNat k m lam) := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  obtain ⟨enc1,_⟩ := start ω x enc
  obtain ⟨t,s',tb,e,r⟩ := trace_exec steps p s ω _ rep enc1
  let L := H++T++descendingBuckets B v
  let outSteps := 10*L.length+8*v+12
  obtain ⟨halt,qs,output⟩ := actual_output inp cap v T H B s' _ ω r e good
  have cat : oRun balancedOracleProgram ω k m lam f (outSteps+(t+30)) =
      (oStep balancedOracleProgram ω m f)^[outSteps] ((oStep balancedOracleProgram ω m f)^[t] ((oStep balancedOracleProgram ω m f)^[30] x)) := by
    simp only [oRun, Function.iterate_add_apply];rfl
  exact ⟨outSteps+(t+30),qs,by dsimp only [outSteps,L,costUnit] at *;omega,cat ▸ halt,cat ▸ output⟩

end DynApproxIdx.Main.NativeExec
end

section
open DynApproxIdx.Main DynApproxIdx.Main.NativeSweep DynApproxIdx.Main.NativeExec DynApproxIdx.Main.BalancedRefinement

theorem solution (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (input : IsBMRDInput k m lam f)
    (w : ℕ) (width : 6*Nat.clog 2 (m+lam+3) ≤ w) (ω : ℕ → BitVec w)
    (v : ℕ) (T H : List Seg) (B : Bins) (n : ℕ)
    (trace : Trace k m lam f (initial m f) (.report v T H B) n)
    (good : Good m lam f (Cursor.report v T H B).view) :
    let L := H ++ T ++ descendingBuckets B v
    ∃ (t : ℕ) (qs : List Seg), t ≤ 30+n*(120+12*Nat.clog 2 m)+(10*L.length+8*v+12) ∧
      Halted balancedOracleProgram (oRun balancedOracleProgram ω k m lam f t).1 ∧
      (oRun balancedOracleProgram ω k m lam f t).1.output =
        (qs.flatMap fun q => [1,q.1,q.2]) ++ [0,L.length] ++ (L.flatMap fun I => [I.1,I.2]) ++ [v] := by
  have cap := enough_width (show 2 ≤ m by have := input.1;have := input.2.1;omega) input.2.2.1 width
  apply complete_execution input ω cap _ v T H B n trace good
  intro i j q gi gj move
  cases move with
  | levelBig v B h => simpa only [if_pos h] using entry_move input cap v B gi
  | levelSmall v B h => simpa only [if_neg (Nat.not_lt_of_ge h)] using entry_move input cap v B gi
  | stop v T H B h => exact stop_move input cap v T H B gi h
  | finish v H B h => exact finish_move input cap v H B h
  | split v I T H B small yes => exact split_move input cap v I T H B gi small yes
  | hold v I T H B small no => exact hold_move input cap v I T H B gi small no
  | descend v B => exact descend_move cap v B
  | fragment v I H B => exact fragment_move input cap v I H B gi
end
