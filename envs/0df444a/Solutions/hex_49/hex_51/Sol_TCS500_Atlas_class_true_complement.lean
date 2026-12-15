-- Prove2me | solution 1 for TCS500.Atlas.class_true_complement
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:29:28.566474+00:00
-- url     : https://prove2.me/submissions/e5af687f-0890-410d-a69e-d4a8e0ae00dc

import Mathlib
import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations


/-!
# Deterministic Atlas (group A) classes are closed under complement

Infrastructure for `AtlasA`: a deterministic machine has a unique result (independent of the
choice oracle and of the fuel), and negating every `halt` answer turns a decider for `L` into a
decider for `Complement L` with identical time and space.  Consequence: `P` is closed under
complement, hence `P L → NP L ∧ NP (Complement L)` — the trivial inclusion whose strictness is
`TCS0018`.
-/

namespace AtlasAComplement

open AtlasA

/-- Negate the answer of a halting operation; stepping operations are untouched. -/
def flipOp {Q Γ I : Type} : Operation Q Γ I → Operation Q Γ I
  | .halt b => .halt (!b)
  | .step q idir write move emit => .step q idir write move emit

/-- Negate the answers of both alternatives of a branch. -/
def flipBranch {Q Γ I : Type} : Branch (Operation Q Γ I) → Branch (Operation Q Γ I)
  | .one a => .one (flipOp a)
  | .two a b => .two (flipOp a) (flipOp b)

/-- The machine `M` with every answer negated. -/
def flipTM (M : TM) : TM where
  states := M.states
  symbols := M.symbols
  tapes := M.tapes
  table := fun q a t => flipBranch (M.table q a t)

/-- Configurations of `M` and of `flipTM M` have definitionally equal components. -/
def castCfg {M : TM} (s : Config M) : Config (flipTM M) :=
  ⟨s.q, s.p, s.head, s.tape, s.lo, s.hi, s.trail, s.outRev⟩

/-- Negate the answer of a result. -/
def flipRes (r : Result) : Result := { r with yes := !r.yes }

@[simp] theorem flipRes_yes (r : Result) : (flipRes r).yes = !r.yes := rfl
@[simp] theorem flipRes_work (r : Result) : (flipRes r).work = r.work := rfl

theorem castCfg_initial (M : TM) : castCfg (initial M) = initial (flipTM M) := rfl

@[simp] theorem flipTM_table (M : TM) (q a t) :
    (flipTM M).table q a t = flipBranch (M.table q a t) := rfl
@[simp] theorem castCfg_q {M : TM} (s : Config M) : (castCfg s).q = s.q := rfl
@[simp] theorem castCfg_p {M : TM} (s : Config M) : (castCfg s).p = s.p := rfl
@[simp] theorem castCfg_head {M : TM} (s : Config M) : (castCfg s).head = s.head := rfl
@[simp] theorem castCfg_tape {M : TM} (s : Config M) : (castCfg s).tape = s.tape := rfl
@[simp] theorem castCfg_lo {M : TM} (s : Config M) : (castCfg s).lo = s.lo := rfl
@[simp] theorem castCfg_hi {M : TM} (s : Config M) : (castCfg s).hi = s.hi := rfl
@[simp] theorem castCfg_trail {M : TM} (s : Config M) : (castCfg s).trail = s.trail := rfl
@[simp] theorem castCfg_outRev {M : TM} (s : Config M) : (castCfg s).outRev = s.outRev := rfl
@[simp] theorem spaceUsed_castCfg {M : TM} (s : Config M) :
    spaceUsed (castCfg s) = spaceUsed s := rfl

/-- Negating answers preserves determinism. -/
theorem deterministic_flipTM {M : TM} (h : Deterministic M) : Deterministic (flipTM M) := by
  intro q a t
  obtain ⟨op, hop⟩ := h q a t
  refine ⟨flipOp op, ?_⟩
  show flipBranch (M.table q a t) = Branch.one (flipOp op)
  rw [hop]
  rfl

/-- A deterministic machine never consults the choice oracle. -/
theorem exec_oracle_indep {M : TM} (hM : Deterministic M) (x : Bits) (o o' : Nat → Bool) :
    ∀ (fuel : ℕ) (s : Config M), M.exec x o fuel s = M.exec x o' fuel s := by
  intro fuel
  induction fuel with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    obtain ⟨op, hop⟩ := hM s.q (symbolAt x s.p) fun i => s.tape i (s.head i)
    rw [TM.exec, TM.exec, hop]
    cases op with
    | halt b => rfl
    | step q idir write move emit => dsimp only; exact ih _

/-- More fuel never changes a halting answer. -/
theorem exec_mono {M : TM} (x : Bits) (o : Nat → Bool) :
    ∀ (fuel : ℕ) (s : Config M) (r : Result), M.exec x o fuel s = some r →
      M.exec x o (fuel + 1) s = some r := by
  intro fuel
  induction fuel with
  | zero => intro s r h; rw [TM.exec] at h; exact absurd h.symm (Option.some_ne_none r)
  | succ n ih =>
    intro s r h
    rw [TM.exec] at h ⊢
    cases hsel : M.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i)) with
    | one op =>
      rw [hsel] at h
      cases op with
      | halt b => simpa using h
      | step q idir write move emit => dsimp only; exact ih _ _ h
    | two a b =>
      rw [hsel] at h
      by_cases hp : o s.trail.length
      · simp only [hp, if_pos] at h ⊢
        cases b with
        | halt c => simpa using h
        | step q idir write move emit => dsimp only; exact ih _ _ h
      · simp only [hp, if_neg, Bool.false_eq_true, if_false] at h ⊢
        cases a with
        | halt c => simpa using h
        | step q idir write move emit => dsimp only; exact ih _ _ h

theorem exec_mono_le {M : TM} (x : Bits) (o : Nat → Bool) {s : Config M} {r : Result}
    {t t' : ℕ} (hle : t ≤ t') (h : M.exec x o t s = some r) : M.exec x o t' s = some r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ m ih => rw [← Nat.add_assoc]; exact exec_mono x o _ _ _ ih

/-- A deterministic machine has at most one result: neither the oracle nor the fuel matters. -/
theorem exec_unique {M : TM} (hM : Deterministic M) (x : Bits) {s : Config M}
    {o o' : Nat → Bool} {t t' : ℕ} {r r' : Result}
    (h : M.exec x o t s = some r) (h' : M.exec x o' t' s = some r') : r = r' := by
  rw [exec_oracle_indep hM x o o'] at h
  rcases le_total t t' with hle | hle
  · rw [exec_mono_le x o' hle h] at h'; exact Option.some.inj h'
  · rw [exec_mono_le x o' hle h'] at h; exact Option.some.inj h.symm

/-- Running the answer-negated machine is running the machine and negating the answer.
The configuration is spelled out field by field: its components live in types that `flipTM`
leaves definitionally unchanged, so one record serves as a configuration of either machine. -/
theorem exec_flipTM (M : TM) (x : Bits) (o : Nat → Bool) :
    ∀ (fuel : ℕ) (q : Fin (M.states + 1)) (p : Int) (head : Fin M.tapes → Int)
      (tape : Fin M.tapes → Int → Fin (M.symbols + 1)) (lo hi : Fin M.tapes → Int)
      (trail outRev : Bits),
      (flipTM M).exec x o fuel ⟨q, p, head, tape, lo, hi, trail, outRev⟩ =
        ((M.exec x o fuel ⟨q, p, head, tape, lo, hi, trail, outRev⟩).map flipRes) := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro q p head tape lo hi trail outRev
    have hcase : (∃ op, M.table q (symbolAt x p) (fun i => tape i (head i)) = .one op) ∨
        (∃ a b, M.table q (symbolAt x p) (fun i => tape i (head i)) = .two a b) := by
      cases M.table q (symbolAt x p) (fun i => tape i (head i)) with
      | one op => exact Or.inl ⟨op, rfl⟩
      | two a b => exact Or.inr ⟨a, b, rfl⟩
    rw [TM.exec, TM.exec]
    rcases hcase with ⟨op, hsel⟩ | ⟨a, b, hsel⟩
    · simp only [flipTM, hsel, flipBranch, flipOp]
      cases op with
      | halt c => rfl
      | step q' idir write move emit => dsimp only; exact ih _ _ _ _ _ _ _ _
    · simp only [flipTM, hsel, flipBranch, flipOp]
      by_cases hp : o trail.length
      · simp only [hp, if_true]
        cases b with
        | halt c => rfl
        | step q' idir write move emit => dsimp only; exact ih _ _ _ _ _ _ _ _
      · simp only [hp, Bool.false_eq_true, if_false]
        cases a with
        | halt c => rfl
        | step q' idir write move emit => dsimp only; exact ih _ _ _ _ _ _ _ _

/-- The initial-configuration form of `exec_flipTM`. -/
theorem exec_flipTM_initial (M : TM) (x : Bits) (o : Nat → Bool) (fuel : ℕ) :
    (flipTM M).exec x o fuel (initial (flipTM M)) =
      ((M.exec x o fuel (initial M)).map flipRes) :=
  exec_flipTM M x o fuel _ _ _ _ _ _ _ _

/-- **Deterministic classes are closed under complement.**  Negating the answers of a
deterministic decider decides the complement within the same time and space budgets. -/
theorem class_true_complement {time space : Budget} {L : Lang}
    (h : Class true time space L) : Class true time space (Complement L) := by
  obtain ⟨M, hdet, hM⟩ := h
  have hdet' : Deterministic M := hdet rfl
  refine ⟨flipTM M, fun _ => deterministic_flipTM hdet', fun x => ?_⟩
  obtain ⟨htot, hiff⟩ := hM x
  refine ⟨fun choices => ?_, ?_⟩
  · obtain ⟨t, r, hr, ht, hw⟩ := htot choices
    exact ⟨t, flipRes r, by rw [exec_flipTM_initial, hr]; rfl, ht, hw⟩
  · constructor
    · intro hnot
      obtain ⟨t, r, hr, -, -⟩ := htot (fun _ => false)
      have hy : r.yes ≠ true := fun hy => hnot (hiff.mpr ⟨fun _ => false, t, r, hr, hy⟩)
      refine ⟨fun _ => false, t, flipRes r, by rw [exec_flipTM_initial, hr]; rfl, ?_⟩
      simp only [flipRes_yes, Bool.not_eq_true']
      simpa using hy
    · rintro ⟨choices, t, r, hr, hy⟩ hLx
      rw [exec_flipTM_initial] at hr
      cases hmap : M.exec x choices t (initial M) with
      | none => rw [hmap] at hr; simp only [Option.map_none] at hr; exact absurd hr.symm (Option.some_ne_none r)
      | some r0 =>
        rw [hmap] at hr
        have hr0 : flipRes r0 = r := Option.some.inj hr
        obtain ⟨choices', t', r', hr', hy'⟩ := hiff.mp hLx
        have hsame : r0 = r' := exec_unique hdet' x hmap hr'
        rw [← hr0, hsame, flipRes_yes, hy'] at hy
        exact absurd hy (by simp)

/-- `P` is closed under complement. -/
theorem p_complement {L : Lang} (h : P L) : P (Complement L) := by
  obtain ⟨c, d, hc⟩ := h
  exact ⟨c, d, class_true_complement hc⟩

/-- A deterministic decider is in particular a nondeterministic one. -/
theorem np_of_p {L : Lang} (h : P L) : NP L := by
  obtain ⟨c, d, M, -, hM⟩ := h
  exact ⟨c, d, M, by simp, hM⟩

/-- **The trivial inclusion `P ⊆ NP ∩ coNP`.** -/
theorem p_subset_np_cap_conp {L : Lang} (h : P L) : NP L ∧ NP (Complement L) :=
  ⟨np_of_p h, np_of_p (p_complement h)⟩

/-- **`TCS0018` is exactly the strictness of `P ⊆ NP ∩ coNP`:** the two classes coincide as
collections of languages if and only if no language witnesses `TCS0018`. -/
theorem npcap_eq_p_iff_not_TCS0018 :
    (∀ L, (NP L ∧ NP (Complement L)) ↔ P L) ↔ ¬ TCS0018 := by
  constructor
  · intro h hT
    obtain ⟨L, h1, h2, h3⟩ := hT
    exact h3 ((h L).mp ⟨h1, h2⟩)
  · intro h L
    refine ⟨fun hcap => ?_, p_subset_np_cap_conp⟩
    by_contra h3
    exact h ⟨L, hcap.1, hcap.2, h3⟩

end AtlasAComplement

theorem solution {time space : AtlasA.Budget} {L : AtlasA.Lang}
    (h : AtlasA.Class true time space L) :
    AtlasA.Class true time space (AtlasA.Complement L) :=
  AtlasAComplement.class_true_complement h
