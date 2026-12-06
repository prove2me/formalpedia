-- Prove2me | solution 1 for Kyprianou.Ch09.gridOptionalBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:30:13.482036+00:00
-- url     : https://prove2.me/submissions/53bc503b-9114-4296-af2f-a0f20e4641e6

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Supermartingale Z F P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0 = 0)
    (ρ : Ω → ℕ) (N : ℕ) (hN : ∀ w, ρ w ≤ N)
    (hρ : ∀ k, MeasurableSet[F (t k)] {w | ρ w ≤ k}) :
    Integrable (fun w => Z (t (ρ w)) w) P ∧
      (∫ w, Z (t (ρ w)) w ∂P) ≤ ∫ w, Z 0 w ∂P := by
  let A : Filtration ℕ m := ⟨fun n => F (t n),fun _ _ h => F.mono (ht h),fun n => F.le (t n)⟩
  let Y : ℕ → Ω → ℝ := fun n => Z (t n)
  have hY : Supermartingale Y A P :=
    ⟨fun n => hZ.1 (t n),fun i j hij => hZ.2.1 _ _ (ht hij),fun n => hZ.2.2 (t n)⟩
  let T : Ω → WithTop ℕ := fun w => ρ w
  have hT : IsStoppingTime A T := by
    intro n
    change MeasurableSet[F (t n)] {w | ((ρ w : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)}
    rw [show ({w : Ω | ((ρ w : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ)} : Set Ω) =
      {w : Ω | ρ w ≤ n} from Set.ext (fun w => WithTop.coe_le_coe)]
    exact hρ n
  have hTn : ∀ w, T w ≤ (N : WithTop ℕ) := fun w => WithTop.coe_le_coe.mpr (hN w)
  have hi := integrable_stoppedValue ℕ hT hY.2.2 hTn
  have hle : (fun _ : Ω => (0 : WithTop ℕ)) ≤ T := fun w => by
    change ((0 : ℕ) : WithTop ℕ) ≤ (ρ w : WithTop ℕ)
    exact WithTop.coe_le_coe.mpr (show (0 : ℕ) ≤ ρ w from zero_le)
  have hs := hY.neg.expected_stoppedValue_mono (isStoppingTime_const A 0) hT hle hTn
  have he : stoppedValue Y T = fun w => Z (t (ρ w)) w := by
    funext w
    change Z (t (WithTop.some (ρ w)).untopA) w = Z (t (ρ w)) w
    rfl
  have he' : stoppedValue (-Y) T = fun w => -Z (t (ρ w)) w := by
    funext w
    change -Z (t (WithTop.some (ρ w)).untopA) w = -Z (t (ρ w)) w
    rfl
  rw [he] at hi
  rw [he'] at hs
  simp only [stoppedValue_const, Pi.neg_apply, integral_neg, neg_le_neg_iff] at hs
  rw [show Y 0 = Z 0 from congrArg Z h0] at hs
  exact ⟨hi,hs⟩
