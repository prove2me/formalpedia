-- Prove2me | solution 1 for Sublemma.MO.mo_125636
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:24.608434+00:00
-- url     : https://prove2.me/submissions/b67c4a11-0dd7-4582-8a60-dc5f0c0dacc2

import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

theorem solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      let ConeLE (C : Set V) (x y : V) : Prop := y - x ∈ C
      let IsCone (C : Set V) : Prop :=
        IsClosed C ∧ 0 ∈ C ∧ (∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) ∧
          (∀ x ∈ C, -x ∈ C → x = 0) ∧ ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
      let Solid (C : Set V) : Prop := (interior C).Nonempty
      let IsSupCone (C : Set V) (s : Set V) (u : V) : Prop :=
        (∀ x ∈ s, ConeLE C x u) ∧ ∀ w : V, (∀ x ∈ s, ConeLE C x w) → ConeLE C u w
      let Minihedral (C : Set V) : Prop :=
        ∀ s : Finset V, ∃ u, IsSupCone C (↑s : Set V) u
      let Regular (C : Set V) : Prop :=
        ∀ (x : ℕ → V) (u : V),
          (∀ n, ConeLE C (x n) (x (n + 1))) → (∀ n, ConeLE C (x n) u) →
            ∃ L : V, Filter.Tendsto x Filter.atTop (nhds L)
      ¬FiniteDimensional ℝ V →
      ∀ C : Set V, IsCone C → Solid C → Minihedral C → ¬Regular C := by
  intro V _ _ _ ConeLE IsCone Solid IsSupCone Minihedral Regular hfin C hC _ hmin _
  obtain ⟨u, -, hu⟩ := hmin ∅
  have key : ∀ x : V, x ∈ C := by
    intro x
    have h := hu (u + x) (by simp)
    simpa [ConeLE] using h
  apply hfin
  have h0 : ∀ x : V, x = 0 := fun x => hC.2.2.2.1 x (key x) (key (-x))
  have : Subsingleton V := ⟨fun a b => by rw [h0 a, h0 b]⟩
  infer_instance
