-- Prove2me | solution 1 for PvsNP.replica_diagonal_rectangle_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:41.859734+00:00
-- url     : https://prove2.me/submissions/3847c091-5dc0-4f58-9830-db201b7fe388

import Mathlib

set_option autoImplicit false

namespace PvsNP.ReplicatedTapeGuardSeparation

abbrev Word (width : ℕ) := Fin width → Bool

abbrev Address (width : ℕ) := Word width × Fin width

/-- The two tapes apply the same mask to each corresponding seed bit. -/
def replica {width : ℕ} (seed : Word width) (address : Address width) : Bool :=
  xor (seed address.2) (address.1 address.2)

/-- A synchronous comparison can cancel the mask at any position, including
the first mismatch or a cutoff inside a block. -/
theorem replica_bit_equal_iff {width : ℕ} (x y mask : Word width) (i : Fin width) :
    replica x (mask, i) = replica y (mask, i) ↔ x i = y i := by
  change xor (x i) (mask i) = xor (y i) (mask i) ↔ x i = y i
  cases x i <;> cases y i <;> cases mask i <;> decide

theorem replica_equal_iff {width : ℕ} (x y : Word width) : replica x = replica y ↔ x = y := by
  constructor
  · intro equal
    funext i
    exact (replica_bit_equal_iff x y (fun _ => false) i).mp
      (congrFun equal ((fun _ => false), i))
  · rintro rfl
    rfl

/-- Each single replica contains every seed-width word among its blocks. -/
theorem every_word_occurs_as_a_replica_block {width : ℕ} (seed target : Word width) :
    ∃ mask : Word width, ∀ i : Fin width, replica seed (mask, i) = target i := by
  refine ⟨fun i => xor (seed i) (target i), fun i => ?_⟩
  change xor (seed i) (xor (seed i) (target i)) = target i
  cases seed i <;> cases target i <;> decide

/-- Even allowing arbitrary predicates on each separate view, covering an
exact diagonal relation by rectangles needs one piece per seed. -/
theorem card_le_exact_view_rectangles {Seed Left Right Part : Type}
    [Fintype Seed] [Fintype Part]
    (leftView : Seed → Left) (rightView : Seed → Right)
    (leftGuard : Part → Left → Prop) (rightGuard : Part → Right → Prop)
    (cover : ∀ x y, (∃ p, leftGuard p (leftView x) ∧ rightGuard p (rightView y)) ↔ x = y) :
    Fintype.card Seed ≤ Fintype.card Part := by
  classical
  have diagonals (x : Seed) : ∃ p, leftGuard p (leftView x) ∧ rightGuard p (rightView x) :=
    (cover x x).mpr rfl
  choose part inLeft inRight using diagonals
  apply Fintype.card_le_of_injective part
  intro x y same
  apply (cover x y).mp
  exact ⟨part x, inLeft x, same ▸ inRight y⟩

/-- A two-view cover of the successful native comparison on generated
replicas has at least `2 ^ width` separately guarded alternatives. -/
theorem replica_rectangle_count {width : ℕ} {Part : Type} [Fintype Part]
    (leftGuard rightGuard : Part → (Address width → Bool) → Prop)
    (cover : ∀ x y : Word width,
      (∃ p, leftGuard p (replica x) ∧ rightGuard p (replica y)) ↔ replica x = replica y) :
    2 ^ width ≤ Fintype.card Part := by
  have bound := card_le_exact_view_rectangles replica replica leftGuard rightGuard
    (fun x y => (cover x y).trans (replica_equal_iff x y))
  simpa only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using bound

/-- An unguarded address may hold either bit. A specified read must match
the initial content at that address. -/
def holds {Loc : Type} (guard : Loc → Option Bool) (initial : Loc → Bool) : Prop :=
  ∀ i b, guard i = some b → initial i = b

/-- A nonempty literal guard cylinder forcing equality on two unrestricted
Boolean tapes specifies every compared bit on both tapes. -/
theorem equal_tapes_force_total_guard {Loc : Type} (guard : Bool × Loc → Option Bool)
    (initial : Bool × Loc → Bool) (possible : holds guard initial)
    (sound : ∀ tape, holds guard tape → ∀ i, tape (false, i) = tape (true, i)) :
    ∀ cell, (guard cell).isSome := by
  classical
  intro cell
  cases registered : guard cell with
  | some value => simp
  | none =>
    let flipped : Bool × Loc → Bool := fun pos => if pos = cell then !initial pos else initial pos
    have alsoPossible : holds guard flipped := by
      intro pos val known
      have different : pos ≠ cell := by
        rintro rfl
        rw [registered] at known
        contradiction
      simp [flipped, different, possible _ _ known]
    have equalBefore := sound initial possible cell.2
    have equalAfter := sound flipped alsoPossible cell.2
    rcases cell with ⟨side, address⟩
    cases side
    · simp [flipped, ← equalBefore] at equalAfter
    · simp [flipped, equalBefore] at equalAfter

/-- The exact flat support for a successful unconstrained comparison covers
all positions of the two generated-size tape fragments. -/
theorem replica_literal_guard_count {width : ℕ} (guard : Bool × Address width → Option Bool)
    (initial : Bool × Address width → Bool) (possible : holds guard initial)
    (sound : ∀ tape, holds guard tape → ∀ i, tape (false, i) = tape (true, i)) :
    (Finset.univ.filter fun cell => (guard cell).isSome).card = 2 * (width * 2 ^ width) := by
  classical
  have every := equal_tapes_force_total_guard guard initial possible sound
  rw [Finset.filter_eq_self.mpr (fun _ _ => every _), Finset.card_univ]
  simp [Address, Word, Nat.mul_comm width]

end PvsNP.ReplicatedTapeGuardSeparation

theorem solution {width : ℕ} {Part : Type} [Fintype Part]
    (leftGuard rightGuard : Part → (((Fin width → Bool) × Fin width) → Bool) → Prop)
    (cover : ∀ x y : Fin width → Bool,
      let replica := fun (s : Fin width → Bool) (p : (Fin width → Bool) × Fin width) =>
        xor (s p.2) (p.1 p.2)
      (∃ p, leftGuard p (replica x) ∧ rightGuard p (replica y)) ↔ replica x = replica y) :
    2 ^ width ≤ Fintype.card Part := by
  exact PvsNP.ReplicatedTapeGuardSeparation.replica_rectangle_count leftGuard rightGuard cover
