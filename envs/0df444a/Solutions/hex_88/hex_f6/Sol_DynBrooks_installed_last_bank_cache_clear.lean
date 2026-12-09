-- Prove2me | solution 1 for DynBrooks.installed_last_bank_cache_clear
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:24:05.646748+00:00
-- url     : https://prove2.me/submissions/12c6cc29-bd7c-436a-82fb-ad67c9a2dc68

import Definitions.hex_71.hex_7d.Def_DynBrooks_LastBankCacheClear

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private def headOps (R B : ℕ) : List BankWordAction :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  [.literal 14 (2*stride),.mul 18 (last R B) 14,.literal 4 (packedPageField base stride 0 (sharedCacheField B 0)),
   .add 4 4 18,.sub 2 4 4,.literal 12 2]

private def tile : List BankWordAction := [.store 4 2,.add 4 4 12]
private def paint : ℕ → List BankWordAction | 0 => [] | n+1 => tile++paint n
private def clearOps (R B : ℕ) : List BankWordAction := headOps R B++paint B

private theorem paintCode (xs : List ℕ) : ∀e,
    (RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit e=
      BankWordAction.code (paint xs.length) := by
  induction xs with
  | nil => intro e; rfl
  | cons a xs ih =>
    intro e
    change [.store 4 2,.add 4 4 12]++(RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit (e+2)=BankWordAction.code (tile++paint xs.length)
    rw [ih]
    simp only [BankWordAction.code,List.flatMap_append]; rfl

private theorem shape (R B e : ℕ) : (clearLastCaches R B).emit e=BankWordAction.code (clearOps R B) := by
  have chunks (site : ℕ) : (RelocatableBankBlock.allBanks B (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12])).emit site=
      BankWordAction.code (paint B) := by unfold RelocatableBankBlock.allBanks; simpa only [List.length_range] using paintCode (List.range B) site
  simp only [clearLastCaches,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq]
  rw [chunks]
  simp only [RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil,clearOps,headOps,
    BankWordAction.code,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,BankWordAction.emit,List.append_assoc]
  rfl

private theorem valid (R B : ℕ) : ∀op∈clearOps R B,op.valid := by
  have head : ∀ op∈headOps R B,op.valid := by
    intro op h
    simp only [headOps,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [BankWordAction.valid]
  have rest (l : ℕ) : ∀ op∈paint l,op.valid := by
    induction l with
    | zero => simp [paint]
    | succ l ih =>
      intro op mem
      cases List.mem_append.mp mem with
      | inr h => exact ih _ h
      | inl h => simp only [tile,List.mem_cons,List.mem_nil_iff,or_false] at h; rcases h with rfl|rfl <;> simp [BankWordAction.valid]
  intro op mem
  exact (List.mem_append.mp mem).elim (head op) (rest B op)

private theorem paintExec {w : ℕ} (start : ℕ) (large : 32 ≤ start) (v : BitVec w) (count : ℕ) :
    ∀ (i : ℕ) (m : ℕ → BitVec w), m 4=BitVec.ofNat w (start+2*i) → m 2=v → m 12=BitVec.ofNat w 2 →
    (∀j<count,start+2*(i+j)<2^w) →
    let d := BankWordAction.execute (paint count) m
    (∀j<count,d (start+2*(i+j))=v) ∧ (∀a,a≠4 → (∀j<count,a≠start+2*(i+j)) → d a=m a) := by
  induction count with
  | zero =>
    intro i m _ _ _ _
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩
  | succ n ih =>
    intro i m ptr val stepSize bounds
    let pos := start+2*i
    let off := start+2*(i+1)
    let m0 := Function.update m pos v
    let m1 := Function.update m0 4 (BitVec.ofNat w off)
    have fits : pos<2^w := by simpa [pos] using bounds 0 (by omega)
    have big : 32 ≤ pos := by dsimp [pos]; omega
    have pointer : (m 4).toNat=pos := by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    have tileRun : BankWordAction.execute tile m=m1 := by
      have first : (BankWordAction.store 4 2).applyMem m=m0 := by change Function.update m (m 4).toNat (m 2)=_; rw [pointer,val]
      change (BankWordAction.add 4 4 12).applyMem ((BankWordAction.store 4 2).applyMem m)=_
      rw [first]
      change Function.update m0 4 (m0 4+m0 12)=_
      have p4 : m0 4=m 4 := Function.update_of_ne (by omega : 4≠pos) _ _
      have p12 : m0 12=m 12 := Function.update_of_ne (by omega : 12≠pos) _ _
      rw [p4,p12,ptr,stepSize,BitVec.ofNat_add_ofNat]
      have addr : start+2*i+2=off := by dsimp [off]; omega
      rw [addr]
    have m4 : m1 4=BitVec.ofNat w off := Function.update_self ..
    have m2 : m1 2=v := by simpa [m1,m0,Function.update_of_ne (by omega : 2≠pos)] using val
    have m12 : m1 12=BitVec.ofNat w 2 := by simpa [m1,m0,Function.update_of_ne (by omega : 12≠pos)] using stepSize
    have bnd (j : ℕ) (hj : j<n) : start+2*(i+1+j)<2^w := by
      have := bounds (j+1) (by omega); omega
    have tail := ih (i+1) m1 m4 m2 m12 bnd
    have all : BankWordAction.execute (paint (n+1)) m=BankWordAction.execute (paint n) m1 := by
      change List.foldl _ m (tile++paint n)=_; rw [List.foldl_append]; exact congrArg (BankWordAction.execute (paint n)) tileRun
    dsimp only; rw [all]
    constructor
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,tail.2 _ (by omega) (by intro j hj; omega)]
        change m1 pos=v; simp [m1,m0,Function.update_of_ne (by omega : pos≠4)]
      | succ j =>
        have eq : i+(j+1)=i+1+j := by omega
        rw [eq]; exact tail.1 j (by omega)
    · intro a a4 diff
      have aPos : a≠pos := by simpa [pos] using diff 0 (by omega)
      have off' (j : ℕ) (hj : j<n) : a≠start+2*(i+1+j) := by
        have := diff (j+1) (by omega); omega
      rw [tail.2 a a4 off']
      simp [m1,m0,Function.update_of_ne a4,Function.update_of_ne aPos]
private theorem head_eff {w} (R B n : ℕ) (m : ℕ → BitVec w)
    (lastRow : m (last R B)=BitVec.ofNat w n) :
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let t := BankWordAction.execute (headOps R B) m
    t 4=BitVec.ofNat w (F n (sharedCacheField B 0)) ∧ t 2=0 ∧ t 12=BitVec.ofNat w 2 ∧
    ∀ a, a∉({0,2,4,12,14,18} : Finset ℕ) → t a=m a := by
  let l := last R B
  have large : 32 ≤ last R B := by simp [last,packedPageField,sharedBankBase];omega
  have l0 : last R B ≠ 0 := by omega
  have l14 : last R B ≠ 14 := by omega
  have coord : packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B 0)+n*(2*sharedBankStride B)=
      packedPageField (sharedBankBase R B) (sharedBankStride B) n (sharedCacheField B 0) := by unfold packedPageField;ring
  dsimp only
  constructor
  · simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl,Function.update_of_ne l14,
      Function.update_of_ne l0,lastRow,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,coord]
  constructor
  · simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl]
  constructor
  · simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl]
  intro a ha
  simp at ha
  simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl,Function.update_of_ne,ha]
theorem solution (hops : NativeWordActionsSpec) : LastBankCacheClearSpec := by
  intro R B e w n P ω s;dsimp only;intro hb pc installed row fit
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let a := F n (sharedCacheField B 0)
  let m := BankWordAction.execute (headOps R B) s.mem
  let out := BankWordAction.execute (paint B) m
  have ⟨ptr,value,stepSize,hframe⟩ := head_eff R B n s.mem row
  have big : 32 ≤ a := by dsimp [a,F,sharedBankBase,packedPageField]; omega
  have coord (j : ℕ) : a+2*j=F n (sharedCacheField B j) := by dsimp [a,F,packedPageField,sharedCacheField]; ring
  have range (j : ℕ) (hj : j<B) : a+2*(0+j)<2^w := by
    rw [Nat.zero_add,coord];apply fieldBound fit (by omega)
    dsimp [sharedBankStride,sharedCacheField]; omega
  have paintResult := paintExec a big (0:BitVec w) B 0 m (by simpa using ptr) value stepSize range
  simp only [Nat.zero_add] at paintResult
  obtain ⟨lane,keep⟩ := paintResult
  have outs : BankWordAction.execute (clearOps R B) s.mem=out := by
    change List.foldl _ s.mem (headOps R B++paint B)=_; rw [List.foldl_append]; rfl
  have equal := shape R B e
  have link : PackedCodeAt P e (BankWordAction.code (clearOps R B)) := equal ▸ installed
  have len : (BankWordAction.code (clearOps R B)).length=(clearLastCaches R B).size := by rw [←equal,(clearLastCaches R B).length]
  have result := hops (clearOps R B) (valid R B) P e w ω s pc link
  rw [len,outs] at result
  obtain ⟨endMem,clock⟩ := result
  rw [endMem]
  refine ⟨fun b hb => ?_,?_,clock⟩
  · change out (F n (sharedCacheField B b))=_;rw [←coord];exact lane b hb
  intro z hz avoid
  have z4 : z≠4 := by intro eq; apply hz;simp [eq]
  exact (keep z z4 (fun j hj => by rw [coord];exact avoid j hj)).trans (hframe z hz)
