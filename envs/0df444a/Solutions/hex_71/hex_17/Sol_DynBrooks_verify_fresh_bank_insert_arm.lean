-- Prove2me | solution 1 for DynBrooks.verify_fresh_bank_insert_arm
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:25:53.92025+00:00
-- url     : https://prove2.me/submissions/8fbaab3a-c7cf-4025-a172-b146d80e0119

import Definitions.hex_a1.hex_23.Def_DynBrooks_FreshBankArm

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem keyWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) (le : j ≤ pages.length) :
    sharedLaneWord B pages cells cache j (4*b+2)=BitVec.ofNat w (sharedRowKeys cells pages b j) := by
  have look : j-1<pages.length := by omega
  rw [sharedLaneWord,if_neg (by omega : ¬(j=0 ∨ pages.length<j))]
  simp [sharedRowKeys,show 4*b+2<4*B by omega,show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega,
    List.getElem?_eq_getElem look,show j≠0 by omega]
private theorem cacheWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) :
    sharedLaneWord B pages cells cache j (sharedCacheField B b)=tournamentCacheWord w pages.length (cache b) j := by
  let f := sharedCacheField B b
  have fl : 4*B < f := by dsimp [f,sharedCacheField]; omega
  have hi : f<5*B+1 := by dsimp [f,sharedCacheField]; omega
  have bank : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  change sharedLaneWord B pages cells cache j f=_
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,le,show ¬(j=0 ∨ pages.length<j) by omega,
      show ¬f<4*B by omega,show f≠4*B by omega,hi,bank]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0<j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

theorem solution (halloc : InstalledBankPageImageSpec) (hput : InstalledBankPayloadSpec)
    (hrepair : InstalledBankRepairAllSpec) (hlayout : FreshBankLayoutSpec) (hplan : SharedBankWritePlanSpec) :
    FreshBankArmSpec := by
  intro R B b e w P ω s pre cells st
  dsimp only; intro hw hb fresh occupied cap prepared pc code
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let v := s.mem 10
  let n := st.pages.length+1
  let L := st.pages++[q]
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let p := 4*b+k%2
  let m := 4*b+2
  let src := row R B
  let after := cells.update (b,k) v
  let old := freshLeafCache w st.pages.length st.cache
  let newC := afterBankCache B cells st.pages st.cache b k v
  let A := allocate R B
  let S := payloadUpdate R B b
  let T := repairAll R B src
  let e1 := e+A.size
  let e2 := e1+S.size
  let C := newArm R B b
  have total : C.size=A.size+S.size+T.size := by
    change A.size+(S.size+(T.size+0))=_
    omega
  have installed : PackedCodeAt P e (A.emit e++(S.emit e1++T.emit e2)) := by
    convert code using 1
    change _ = A.emit e++(S.emit e1++(T.emit e2++[]))
    simp
  have tail' : PackedCodeAt P e1 (S.emit e1++T.emit e2) := by simpa only [A.length] using rightCode installed
  have tCode : PackedCodeAt P e2 (T.emit e2) := by simpa only [S.length] using rightCode tail'
  let a := run P ω pre A.size
  have opened := halloc R B b e w P ω s pre cells st hb fresh cap prepared pc (leftCode installed)
  dsimp only at opened
  change a.mem 6=s.mem 6 ∧ a.mem 10=v ∧ a.mem src=BitVec.ofNat w n ∧ a.mem 30=BitVec.ofNat w n ∧
    (∀j,j%2=1 → (a.mem j).toNat=2*stride*pageNumber L j) ∧
    (∀j,0<j → ∀f,f<stride → a.mem (F j f)=sharedLaneWord B L cells old j f) ∧
    BankPayloadView base B a cells ∧
    (∀j,j∉({0,2,4,12,14,18,30,src,q,F n (4*B)}:Finset ℕ) → (∀t<B,j≠F n (4*t+2)) → a.mem j=pre.mem j) ∧
    ∀u≤A.size,(run P ω pre u).pc=e+u at opened
  obtain ⟨key,value,rowWord,pageWord,directory,raw,payload,allocFrame,allocTime⟩ := opened
  have has : q∈L := by simp [L]
  have missing : q∉st.pages := fresh
  have index : pageNumber L q=n := by simp [pageNumber,has,L,n,List.idxOf_append_of_notMem missing]
  have ln : L.length=n := by simp [L,n]
  have fitsL : bankFits (sharedBankGuard R B) w L.length := ln ▸ cap
  let d := run P ω a S.size
  have updated := hput R B b hb P e1 w ω a cells L (by omega) (allocTime _ le_rfl) (leftCode tail') payload
    (fun j => directory _ (slot_odd j)) (by rw [key]; exact has) fitsL
  dsimp only at updated
  rw [key,value] at updated
  change BankPayloadView base B d after ∧ d.mem (F (pageNumber L q) p)=v ∧
    d.mem (F (pageNumber L q) m)=BitVec.ofNat w (bankPageMinimum after b q) ∧
    (∀i,i≠0 → i≠2 → i≠4 → i≠8 → i≠12 → i≠14 → i≠F (pageNumber L q) p → i≠F (pageNumber L q) m → d.mem i=a.mem i) ∧
    ∀u≤S.size,(run P ω a u).pc=e1+u at updated
  rw [index] at updated
  obtain ⟨_,put,min,putFrame,putTime⟩ := updated
  have fs : 2<stride ∧ 4*B<stride := by dsimp [stride,sharedBankStride]; omega
  have pp : p<stride := by dsimp [p,stride,sharedBankStride]; omega
  have mp : m<stride := by dsimp [m,stride,sharedBankStride]; omega
  have ms (a : ℕ) (ab : a<B) : 4*a+2<stride := by dsimp [stride,sharedBankStride]; omega
  have cs (a : ℕ) (ab : a<B) : sharedCacheField B a<stride := by dsimp [stride,sharedBankStride,sharedCacheField]; omega
  have high (j f : ℕ) : 32 ≤ F j f := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  have even (j f : ℕ) : F j f%2=0 := by simp [F,packedPageField]
  have npos : 0<n := by dsimp [n]; omega
  have eqF (j j' f g : ℕ) (hf : f<stride) (hg : g<stride) : F j f=F j' g ↔ j=j' ∧ f=g := sameField hf hg
  have layout := hlayout.1 w B b k cells st.pages st.cache v hb st.live missing
  have midImage (j : ℕ) (hj : 0<j) (f : ℕ) (hf : f<stride) : d.mem (F j f)=sharedLaneWord B L after old j f := by
    rw [layout.2.1 j f hf]
    change _=if j=n ∧ f=p then v else if j=n ∧ f=m then _ else sharedLaneWord B L cells old j f
    by_cases hit : j=n ∧ f=p
    · rw [if_pos hit,hit.1,hit.2]; exact put
    rw [if_neg hit]; by_cases lh : j=n ∧ f=m
    · rw [if_pos lh,lh.1,lh.2]; exact min
    rw [if_neg lh]
    have big := high j f
    exact (putFrame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun h => hit ((eqF _ _ _ _ hf pp).mp h)) (fun h => lh ((eqF _ _ _ _ hf mp).mp h))).trans (raw j hj f hf)
  have oldBound (b : ℕ) (bh : b<B) (j : ℕ) (jp : 0<j) (jl : j≤n) : old b j<2^w := by
    by_cases eq : j=n
    · change Function.update (st.cache b) n (2^w-1) j<2^w
      rw [eq,Function.update_self]; have := Nat.two_pow_pos w; omega
    · change Function.update (st.cache b) n (2^w-1) j<2^w
      rw [Function.update_of_ne eq]; exact (st.bounded b bh j jp (by dsimp [n] at jl eq; omega)).2
  have bounds := (hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)).2.2.2.2.2.1
  have updL : afterBankPages B cells st.pages b k v=L := by
    change (if q∈st.pages then _ else if bankPageOccupied B after q then _ else _)=L
    rw [if_neg missing,if_pos occupied]
  rw [updL] at bounds
  have keys (b : ℕ) (bh : b<B) (j : ℕ) (jp : 0<j) (jl : j ≤ n) : sharedRowKeys after L b j<2^w ∧
      old b j<2^w ∧ d.mem (F j (4*b+2))=BitVec.ofNat w (sharedRowKeys after L b j) := by
    have le : j ≤ L.length := ln ▸ jl
    exact ⟨(bounds b bh j jp le).1,oldBound b bh j jp jl,(midImage j jp _ (ms b bh)).trans (keyWord after L old bh jp le)⟩
  have caches (b : ℕ) (bh : b<B) (j : ℕ) (jp : 0<j) : d.mem (F j (sharedCacheField B b))=tournamentCacheWord w n (old b) j := by
    rw [←ln]; exact (midImage j jp _ (cs b bh)).trans (cacheWord after L old bh jp)
  have noScratch (i : ℕ) (hi : 28 ≤ i) : i∉installedRepairTemps := by
    simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
  have srcForm : src=F 0 2 := rfl
  have sbig : 32 ≤ src := srcForm ▸ high 0 2
  have srcOff (j : ℕ) (jp : 0<j) (f : ℕ) (hf : f<stride) : src≠F j f :=
    fun h => by rw [srcForm] at h; have z := ((eqF _ _ _ _ fs.1 hf).mp h).1; omega
  have srcOk := (putFrame src (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (srcOff n npos p pp) (srcOff n npos m mp)).trans rowWord
  obtain ⟨t,tBound,tEnd,result,repairFrame,safe⟩ := hrepair R B src e2 w P ω d n n
    (fun b => sharedRowKeys after L b) old hw le_rfl cap (putTime _ le_rfl) srcOk (noScratch src (by omega))
    (fun b hb j h => srcOff j (pathPositive n j h) _ (cs b hb)) tCode keys caches
  let z := run P ω d t
  change z.pc=e2+T.size at tEnd
  change t ≤ T.size+B*(29*(tournamentPath n).length+2) at tBound
  change ∀b<B,∀j,0<j → z.mem (F j (sharedCacheField B b))=tournamentCacheWord w n
    (refreshTournament n (sharedRowKeys after L b) (old b) n) j at result
  change ∀i,i∉installedRepairTemps → (∀b<B,∀j∈tournamentPath n,i≠F j (sharedCacheField B b)) → z.mem i=d.mem i at repairFrame
  have secondFrame (i : ℕ) (off : ∀j,0<j → ∀f,f<stride → i≠F j f) (sr : i∉installedRepairTemps) :
      z.mem i=a.mem i := by
    have rs : i≠0 ∧ i≠2 ∧ i≠4 ∧ i≠8 ∧ i≠12 ∧ i≠14 := by
      simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton] at sr; omega
    exact (repairFrame i sr (fun b bh j h => off j (pathPositive n j h) _ (cs b bh))).trans
      (putFrame i rs.1 rs.2.1 rs.2.2.1 rs.2.2.2.1 rs.2.2.2.2.1 rs.2.2.2.2.2 (off _ npos _ pp) (off _ npos _ mp))
  have finalImage (j : ℕ) (jp : 0<j) (f : ℕ) (hf : f<stride) : z.mem (F j f)=sharedLaneWord B L after newC j f := by
    rw [hlayout.2 w B after L old newC j f hf]
    by_cases gt : 4*B<f
    · rw [if_pos ⟨jp,gt⟩]
      let b' := f-(4*B+1)
      have bh : b'<B := by dsimp [b',stride,sharedBankStride] at *; omega
      have loc : sharedCacheField B b'=f := by dsimp [sharedCacheField,b']; omega
      have h := result b' bh j jp
      rw [loc,layout.2.2 occupied b'] at h
      rw [ln]; exact h
    · rw [if_neg (by omega : ¬(0<j ∧ 4*B<f))]
      have off (b : ℕ) (bh : b<B) (l : ℕ) (_ : l∈tournamentPath n) : F j f≠F l (sharedCacheField B b) := by
        intro eq; have z' := ((eqF _ _ _ _ hf (cs b bh)).mp eq).2; unfold sharedCacheField at z'; omega
      exact (repairFrame _ (noScratch _ (by have := high j f; omega)) off).trans (midImage j jp f hf)
  have combined : run P ω pre (A.size+S.size+t)=z := by rw [forward,forward]
  refine ⟨A.size+S.size+t,?_,?_,?_,?_,?_,?_,?_⟩
  · change _ ≤ C.size+B*(29*(tournamentPath n).length+2); rw [total]; omega
  · rw [combined]; change z.pc=e+C.size; rw [total]; dsimp [e2,e1] at tEnd; omega
  · rw [combined]
    exact (secondFrame 30 (fun j _ f _ => by have := high j f; omega) (noScratch _ (by decide))).trans pageWord
  · intro i odd; rw [combined]
    have o : ∀j,0<j → ∀f,f<stride → i≠F j f := fun j _ f _ => by have := even j f; omega
    have nr : i∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    rw [secondFrame i o nr]; exact directory i odd
  · intro j jp f hf; rw [combined]; exact finalImage j jp f hf
  · intro i hi ev nt ns off; rw [combined,secondFrame i off (noScratch i hi)]
    apply allocFrame
    · have hq := slot_odd k; change q%2=1 at hq
      have zz : i≠F n (4*B) := off n npos (4*B) fs.2
      change i≠src at ns
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    · intro b' h; exact off n npos _ (ms b' h)
  · intro u hu
    change e ≤ (run P ω pre u).pc ∧ (run P ω pre u).pc<e+C.size
    rw [total]
    by_cases early : u<A.size
    · rw [allocTime u (by omega)]; omega
    by_cases middle : u<A.size+S.size
    · have eq : u=A.size+(u-A.size) := by omega
      rw [eq,forward]; change e ≤ (run P ω a (u-A.size)).pc ∧ (run P ω a (u-A.size)).pc<_
      rw [putTime _ (by omega)]; dsimp [e1]; omega
    · have eq : u=(A.size+S.size)+(u-(A.size+S.size)) := by omega
      have inner : u-(A.size+S.size)<t := by omega
      have sp := safe _ inner
      rw [eq,forward,forward]; change e ≤ (run P ω d _).pc ∧ (run P ω d _).pc<_
      change e2 ≤ (run P ω d _).pc ∧ (run P ω d _).pc<e2+T.size at sp
      dsimp [e2,e1] at sp; omega
