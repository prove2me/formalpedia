-- Prove2me | solution 2 for ChachaPolyBoringssl.goalOk_xchacha20_poly1305
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-04T08:55:47.526016+00:00
-- url     : https://prove2.me/submissions/1f62227a-7fdd-417f-96d1-41cb697e6b5b

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

/-! Disproof of `ChachaPolyBoringssl.NonVacuous`: no hooks meet `pthread_getspecific`, the reliable
`pthread_key_create` and the reliable `pthread_setspecific` contracts together. -/

namespace ChachaPolyNonvacDis

open Arm64 ProofLib VerifiedLibraries.Musl ChachaPolyBoringssl

/-- Memory with every byte mapped read-write, anonymous, holding `0`. -/
def M : Memory := ⟨fun _ => some (some Perm.rw, 0#8)⟩

/-- The heap owning, read-write with byte `0`, every address outside `S`. -/
noncomputable def rest (S : BitVec 64 → Prop) [DecidablePred S] : Heap :=
  { phys := fun a => if S a then none else some (.rw 0#8) }

/-- A heap with no memory cell and finitely many ghost names. -/
def Ghostly (t : Heap) : Prop := (∀ a, t.phys a = none) ∧ t.GhostValid

theorem union_empty_left (h : Heap) : Heap.empty.union h = h := rfl

theorem disj_empty_left (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
    fun _ => Or.inl rfl⟩
  intro γ k oa v h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

/-- A heap with no ghost state and no reservation is disjoint from any heap whose cells it avoids. -/
theorem disj_pure {t g : Heap} (ha : ∀ γ k, g.auth γ k = none) (hf : ∀ γ k, g.frag γ k = none)
    (hm : ∀ a, g.mapped a = false) (hp : ∀ a, t.phys a = none ∨ g.phys a = none) : t.Disjoint g := by
  refine ⟨fun a => ?_, fun γ k => Or.inr (ha γ k), fun γ k => Or.inr (hf γ k), ?_,
    fun a => Or.inr (hm a)⟩
  · rcases hp a with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro γ k oa v h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · rw [hf] at h; cases h
    · rw [ha] at h; cases h

theorem ghostValid_union {h g : Heap} (d : h.Disjoint g) (v : (h.union g).GhostValid) :
    h.GhostValid ∧ g.GhostValid := by
  obtain ⟨B, hB⟩ := v
  refine ⟨⟨B, fun γ hγ k => ?_⟩, ⟨B, fun γ hγ k => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := hB γ hγ k
    constructor
    · cases e : h.auth γ k with
      | none => rfl
      | some x => simp [Heap.union, e] at e1
    · cases e : h.frag γ k with
      | none => rfl
      | some x => simp [Heap.union, e] at e2
  · obtain ⟨e1, e2⟩ := hB γ hγ k
    constructor
    · rcases d.2.1 γ k with e | e
      · simpa [Heap.union, e] using e1
      · exact e
    · rcases d.2.2.1 γ k with e | e
      · simpa [Heap.union, e] using e2
      · exact e

/-- Two disjoint heaps cannot both hold a read-write cell at `a`. -/
theorem none_of_disj_rw {t g : Heap} (d : t.Disjoint g) {a : BitVec 64} {b : BitVec 8}
    (hg : g.phys a = some (.rw b)) : t.phys a = none := by
  rcases d.1 a with e | e | ⟨c, _, e2⟩
  · exact e
  · rw [e] at hg; cases hg
  · rw [e2] at hg; cases hg

theorem pts_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytes a bs).holds h → ∀ (i : Nat), i < bs.length →
      ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      exact ⟨b, by simp [Heap.union, Heap.singleton]⟩
    | succ i =>
      obtain ⟨c, hc⟩ := ih (a + 1#64) h₂ h2h i (by simp at hi; omega)
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [e] at hc
      refine ⟨c, ?_⟩
      show (match (Heap.singleton a b).phys _ with | some b => some b | none => h₂.phys _) = _
      rcases d.1 (a + BitVec.ofNat 64 (i + 1)) with e1 | e1 | ⟨x, _, e2⟩
      · rw [e1]; exact hc
      · rw [e1] at hc; cases hc
      · rw [e2] at hc; cases hc

theorem union_empty (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; simp only [Heap.union, Heap.empty]; cases h.phys a <;> rfl
  · funext γ k; simp only [Heap.union, Heap.empty]; cases h.auth γ k <;> rfl
  · funext γ k; simp only [Heap.union, Heap.empty]; cases h.frag γ k <;> rfl
  · funext a; simp [Heap.union, Heap.empty]

theorem disjoint_empty (h : Heap) : h.Disjoint Heap.empty := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ _ => Or.inr rfl, fun _ _ => Or.inr rfl, ?_,
    fun _ => Or.inr rfl⟩
  intro γ k oa v h
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

theorem sep_emp (P : SepProp) : (P ∗ emp) = P := by
  apply SepProp.ext
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, -, rfl, hP, rfl⟩
    rw [union_empty]; exact hP
  · intro hP
    exact ⟨h, Heap.empty, disjoint_empty h, (union_empty h).symm, hP, rfl⟩

/-- The four bytes of `a ↦₃₂ v` are read-write cells of its heap. -/
theorem pointsTo32_rw (a : BitVec 64) (v : BitVec 32) (h : Heap) (hh : (a ↦₃₂ v).holds h)
    (i : Nat) (hi : i < 4) : ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b) := by
  have e : (a ↦₃₂ v) = pointsToBytes a
      [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8] := by
    have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
    have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
    simp only [pointsTo32, pointsToBytes, sep_emp, BitVec.add_zero, h2, h3]
  rw [e] at hh
  exact pts_phys _ a h hh i (by simpa using hi)

/-- The stack pointer and the key cell of the three calls. -/
def sp0 : BitVec 64 := 0x10000#64
def kp0 : BitVec 64 := 0x100000#64

def InStack (a : BitVec 64) : Prop := InRegion (sp0 - BitVec.ofNat 64 externStack) externStack a

instance : DecidablePred InStack := fun a => by unfold InStack InRegion; infer_instance

def InKeyOrStack (a : BitVec 64) : Prop := InRegion kp0 4 a ∨ InStack a

instance : DecidablePred InKeyOrStack := fun a => by unfold InKeyOrStack InRegion; infer_instance

/-- The state at a hook's entry: `x0`, `x1` as given, `sp = sp0`, every byte mapped. -/
def st (x0 x1 : BitVec 64) : State :=
  ({ sp := sp0, mem := M } : State).writeReg64 .x0 x0 |>.writeReg64 .x1 x1

theorem st_x0 (a b : BitVec 64) : (st a b).readReg64 .x0 = a := by
  simp [st, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem st_x1 (a b : BitVec 64) : (st a b).readReg64 .x1 = b := by
  simp [st, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem st_w0 (k : BitVec 32) (b : BitVec 64) : (st (k.setWidth 64) b).readReg32 .x0 = k := by
  have h : (st (k.setWidth 64) b).readReg32 .x0
      = ((st (k.setWidth 64) b).readReg64 .x0).setWidth 32 := rfl
  rw [h, st_x0]
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem st_mem (a b : BitVec 64) : (st a b).mem = M := rfl
theorem st_status (a b : BitVec 64) : (st a b).status = .Running := rfl
theorem st_aligned (a b : BitVec 64) : (st a b).spAligned = true := by
  show ((sp0 &&& 0b1111#64) == 0#64) = true
  decide

/-- The stack heap of the entry state. -/
noncomputable def stk : Heap := regionHeap (sp0 - BitVec.ofNat 64 externStack) externStack M

theorem stk_phys (a : BitVec 64) : stk.phys a = if InStack a then some (.rw (M.read8 a)) else none :=
  rfl

theorem M_read (a : BitVec 64) : M.read8 a = 0#8 := rfl
theorem M_perm (a : BitVec 64) : M.perm a = some Perm.rw := rfl
theorem M_lazy (a : BitVec 64) : M.isLazyFree a = false := rfl
theorem M_anon (a : BitVec 64) : M.isAnon a = true := rfl

/-- A heap whose cells are read-write zeros matches `M`. -/
theorem matches_M {H : Heap} (hp : ∀ a c, H.phys a = some c → c = .rw 0#8) (hv : H.GhostValid) :
    H.Matches M := by
  refine ⟨fun a c hc => ?_, hv, fun a _ => ⟨?_, M_anon a⟩⟩
  · rw [hp a c hc]
    exact ⟨M_read a, M_perm a, M_lazy a⟩
  · rw [M_perm]; rfl

/-- `st x0 x1` meets `cExtern`'s precondition for a ghost-only assertion, next to the rest of
memory. -/
theorem sat_ghost {x0 x1 : BitVec 64} {φ : Prop} (hφ : φ) {P : SepProp} {t : Heap}
    (ht : Ghostly t) (hP : P.holds t) :
    (st x0 x1).mem ⊨
      (⌜φ⌝ ∗ P ∗ ProofLib.stackAt (st x0 x1).sp externStack) ∗ ⟨fun h => h = rest InStack⟩ := by
  have d1 : t.Disjoint stk :=
    disj_pure (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun a => Or.inl (ht.1 a))
  have d2 : (t.union stk).Disjoint (rest InStack) := by
    refine disj_pure (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun a => ?_)
    by_cases h : InStack a
    · exact Or.inr (by simp [rest, h])
    · exact Or.inl (by simp [Heap.union, ht.1 a, stk_phys, h])
  refine ⟨(t.union stk).union (rest InStack), ?_, ?_⟩
  · refine ⟨t.union stk, rest InStack, d2, rfl, ?_, rfl⟩
    refine ⟨Heap.empty, t.union stk, disj_empty_left _, rfl, ⟨rfl, hφ⟩, ?_⟩
    exact ⟨t, stk, d1, rfl, hP, ⟨M, rfl⟩⟩
  · rw [st_mem]
    refine matches_M (fun a c hc => ?_) ?_
    · by_cases h : InStack a
      · simp [Heap.union, ht.1 a, stk_phys, h, M_read] at hc
        exact hc.symm
      · simp [Heap.union, ht.1 a, stk_phys, h, rest] at hc
        exact hc.symm
    · obtain ⟨B, hB⟩ := ht.2
      refine ⟨B, fun γ hγ k => ?_⟩
      obtain ⟨e1, e2⟩ := hB γ hγ k
      exact ⟨by simp [Heap.union, e1, stk, regionHeap, rest],
        by simp [Heap.union, e2, stk, regionHeap, rest]⟩

/-- The normal-return branch is the only one `cExtern` allows. -/
theorem returned {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 sf : State}
    (hp : spec.onPanic x s0 sf = ⌜False⌝) (he : ∀ c, spec.onExit x c s0 sf = ⌜False⌝)
    (ho : spec.onOom x s0 sf = ⌜False⌝) (h : SubroutineOutcome spec x R s0 sf) :
    sf.mem ⊨ spec.post x s0 sf ∗ R := by
  have no : ∀ (m : Memory), ¬ (m ⊨ ⌜False⌝ ∗ R) := by
    rintro m ⟨_, ⟨_, _, _, _, ⟨_, h⟩, _⟩, _⟩
    exact h
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨c, _, h⟩ | ⟨_, h⟩
  · exact h
  · rw [hp] at h; exact (no _ h).elim
  · rw [he] at h; exact (no _ h).elim
  · rw [ho] at h; exact (no _ h).elim

theorem no_hooks (T : Libc.Pthread) (externs : String → Option (State → State))
    (hk : HookSat externs "pthread_key_create" (Libc.keyCreateNoFailSpec T))
    (hs : HookSat externs "pthread_setspecific" (Libc.setSpecificNoFailSpec T))
    (hg : HookSat externs "pthread_getspecific" (Libc.getSpecificSpec T)) : False := by
  obtain ⟨fk, -, okk⟩ := hk
  obtain ⟨fs, -, oks⟩ := hs
  obtain ⟨fg, -, okg⟩ := hg
  -- 1. `pthread_key_create` with all other memory held by the frame: the new key's assertion
  -- can hold no memory cell.
  have step1 : ∃ (k : BitVec 32) (t : Heap), Ghostly t ∧ (T.tsd k 0#64 0#64).holds t := by
    have hks : ∀ a, InRegion kp0 4 a → ¬ InStack a := by
      intro a h1 h2
      unfold InStack at h2
      unfold InRegion kp0 sp0 externStack at *
      bv_omega
    let kc : Heap := regionHeap kp0 4 M
    have d1 : kc.Disjoint stk := by
      refine disj_pure (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun a => ?_)
      by_cases h : InRegion kp0 4 a
      · exact Or.inr (by simp [stk_phys, hks a h])
      · exact Or.inl (by simp [kc, regionHeap, h])
    have d2 : (kc.union stk).Disjoint (rest InKeyOrStack) := by
      refine disj_pure (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun a => ?_)
      by_cases h : InKeyOrStack a
      · exact Or.inr (by simp [rest, h])
      · have h1 : ¬ InRegion kp0 4 a := fun x => h (Or.inl x)
        have h2 : ¬ InStack a := fun x => h (Or.inr x)
        exact Or.inl (by simp [Heap.union, kc, regionHeap, h1, stk_phys, h2])
    have pre : (st kp0 0#64).mem ⊨ (Libc.keyCreateNoFailSpec T).pre (kp0, 0#64) (st kp0 0#64) ∗
        ⟨fun h => h = rest InKeyOrStack⟩ := by
      refine ⟨(kc.union stk).union (rest InKeyOrStack), ?_, ?_⟩
      · refine ⟨kc.union stk, rest InKeyOrStack, d2, rfl, ?_, rfl⟩
        refine ⟨Heap.empty, kc.union stk, disj_empty_left _, rfl,
          ⟨rfl, st_x0 _ _, st_x1 _ _⟩, ?_⟩
        exact ⟨kc, stk, d1, rfl, ⟨M, rfl⟩, ⟨M, rfl⟩⟩
      · rw [st_mem]
        refine matches_M (fun a c hc => ?_) ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩
        by_cases h1 : InRegion kp0 4 a
        · simp [Heap.union, kc, regionHeap, h1, M_read] at hc
          exact hc.symm
        · by_cases h2 : InStack a
          · simp [Heap.union, kc, regionHeap, h1, stk_phys, h2, M_read] at hc
            exact hc.symm
          · have h3 : ¬ InKeyOrStack a := fun h => h.elim h1 h2
            simp [Heap.union, kc, regionHeap, h1, stk_phys, h2, rest, h3] at hc
            exact hc.symm
    obtain ⟨-, -, out⟩ := okk (kp0, 0#64) _ _ (st_status _ _) pre (st_aligned _ _)
    have post := returned rfl (fun _ => rfl) rfl out
    obtain ⟨H, hH, hM⟩ := post
    obtain ⟨H1, HR, dR, rfl, hpost, hR⟩ := hH
    have hR' : HR = rest InKeyOrStack := hR
    subst hR'
    obtain ⟨P0, H2, dP, rfl, ⟨rfl, hr⟩, hpost⟩ := hpost
    rw [union_empty_left] at dR hM
    obtain ⟨Q, S, dQS, rfl, hQ, ⟨mS, hS⟩⟩ := hpost
    have hS' : S = regionHeap (sp0 - BitVec.ofNat 64 externStack) externStack mS := hS
    simp only [hr, if_true] at hQ
    obtain ⟨k, hQ⟩ := hQ
    obtain ⟨K, t, dKt, rfl, hK, ht⟩ := hQ
    refine ⟨k, t, ⟨fun a => ?_, ?_⟩, ht⟩
    · by_cases h1 : InRegion kp0 4 a
      · have hlt : (a - kp0).toNat < 4 := h1
        have ea : a = kp0 + BitVec.ofNat 64 (a - kp0).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
          exact (BitVec.sub_add_cancel a kp0).symm
        have hKa : ∃ b, K.phys a = some (.rw b) := by
          have := pointsTo32_rw kp0 k K hK (a - kp0).toNat hlt
          rwa [← ea] at this
        obtain ⟨b, hb⟩ := hKa
        rcases dKt.1 a with e | e | ⟨c, e, _⟩
        · rw [e] at hb; cases hb
        · exact e
        · rw [e] at hb; cases hb
      · by_cases h2 : InStack a
        · have hSa : S.phys a = some (.rw (mS.read8 a)) := by
            rw [hS']; exact if_pos h2
          have := none_of_disj_rw dQS hSa
          simp only [Heap.union] at this
          cases e : K.phys a with
          | none => simpa [e] using this
          | some c => simp [e] at this
        · have h3 : ¬ InKeyOrStack a := fun h => h.elim h1 h2
          have hRa : (rest InKeyOrStack).phys a = some (.rw 0#8) := by simp [rest, h3]
          have := none_of_disj_rw dR hRa
          simp only [Heap.union] at this
          cases e : K.phys a with
          | none =>
            cases e' : t.phys a with
            | none => rfl
            | some c => simp [e, e'] at this
          | some c => simp [e] at this
    · have v := hM.2.1
      have v1 := (ghostValid_union dR v).1
      have v2 := (ghostValid_union dQS v1).1
      exact (ghostValid_union dKt v2).2
  obtain ⟨k, t, ht, htsd⟩ := step1
  -- 2. `pthread_setspecific(k, 1)`: the assertion for the value 1 holds no memory cell either.
  have step2 : ∃ t' : Heap, Ghostly t' ∧ (T.tsd k 0#64 1#64).holds t' := by
    have pre := sat_ghost (x0 := k.setWidth 64) (x1 := 1#64)
      (φ := (st (k.setWidth 64) 1#64).readReg32 .x0 = k ∧
        (st (k.setWidth 64) 1#64).readReg64 .x1 = 1#64) ⟨st_w0 _ _, st_x1 _ _⟩ ht htsd
    obtain ⟨-, -, out⟩ := oks (k, 0#64, 0#64, 1#64) _ _ (st_status _ _) pre (st_aligned _ _)
    have post := returned rfl (fun _ => rfl) rfl out
    obtain ⟨H, hH, hM⟩ := post
    obtain ⟨H1, HR, dR, rfl, hpost, hR⟩ := hH
    have hR' : HR = rest InStack := hR
    subst hR'
    obtain ⟨P0, H2, dP, rfl, ⟨rfl, hr⟩, hpost⟩ := hpost
    rw [union_empty_left] at dR hM
    obtain ⟨Q, S, dQS, rfl, hQ, ⟨mS, hS⟩⟩ := hpost
    have hS' : S = regionHeap (sp0 - BitVec.ofNat 64 externStack) externStack mS := hS
    simp only [hr, if_true] at hQ
    refine ⟨Q, ⟨fun a => ?_, ?_⟩, hQ⟩
    · by_cases h2 : InStack a
      · have hSa : S.phys a = some (.rw (mS.read8 a)) := by
          rw [hS']; exact if_pos h2
        exact none_of_disj_rw dQS hSa
      · have hRa : (rest InStack).phys a = some (.rw 0#8) := by simp [rest, h2]
        have := none_of_disj_rw dR hRa
        simp only [Heap.union] at this
        cases e : Q.phys a with
        | none => rfl
        | some c => simp [e] at this
    · have v1 := (ghostValid_union dR hM.2.1).1
      exact (ghostValid_union dQS v1).1
  obtain ⟨t', ht', htsd'⟩ := step2
  -- 3. `pthread_getspecific(k)` in one and the same state must return both 0 and 1.
  have step3 : ∀ (v : BitVec 64) (u : Heap), Ghostly u → (T.tsd k 0#64 v).holds u →
      (fg (st (k.setWidth 64) 0#64)).readReg64 .x0 = v := by
    intro v u hu htu
    have pre := sat_ghost (x0 := k.setWidth 64) (x1 := 0#64)
      (φ := (st (k.setWidth 64) 0#64).readReg32 .x0 = k) (st_w0 _ _) hu htu
    obtain ⟨-, -, out⟩ := okg (k, 0#64, v) _ _ (st_status _ _) pre (st_aligned _ _)
    have post := returned rfl (fun _ => rfl) rfl out
    obtain ⟨H, hH, -⟩ := post
    obtain ⟨H1, HR, -, -, hpost, -⟩ := hH
    obtain ⟨Q, S, -, -, hQ, -⟩ := hpost
    obtain ⟨P0, H2, -, -, ⟨-, hx⟩, -⟩ := hQ
    exact hx
  have e0 := step3 0#64 t ht htsd
  have e1 := step3 1#64 t' ht' htsd'
  rw [e0] at e1
  exact absurd e1 (by decide)

end ChachaPolyNonvacDis

theorem ChachaPolyNonvacDis.not_nonVacuous : ¬ ChachaPolyBoringssl.NonVacuous := by
  rintro ⟨cpu, env, externs, hrel, ⟨-, -, -, -, -, -, hH, hR⟩, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hg, -, -, -⟩ := hH
  obtain ⟨-, -, hk, hs, -⟩ := hR hrel
  exact ChachaPolyNonvacDis.no_hooks env.T externs hk hs hg

theorem solution : ¬ ChachaPolyBoringssl.GoalOk .xchacha :=
  fun h => ChachaPolyNonvacDis.not_nonVacuous h.1
