-- Prove2me | solution 1 for NullConeCap.spectral_boost_distance
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:34:23.804532+00:00
-- url     : https://prove2.me/submissions/6a80115d-cf60-4789-bf4f-a256e7383da6

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_7b.hex_c6.Thm_NullConeClock_l2_distance_sq

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ClockBoostProof6
noncomputable section

def boostPhase (α s₀ a : ℝ) : ℂ := Complex.exp (Complex.I * ((α * (a - s₀) : ℝ) : ℂ))

end
end ClockBoostProof6

open ClockBoostProof6

theorem solution {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure X} (T : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (s : X → ℝ)
    (α s₀ : ℝ) (v w : H)
    (phase : ∀ᵐ x ∂μ, T w x = (Complex.exp (Complex.I * ((α * (s x - s₀) : ℝ) : ℂ))) * T v x)
    (moment : Integrable (fun x => (s x - s₀) ^ 2 * ‖T v x‖ ^ 2) μ) :
    ‖w - v‖ ^ 2 ≤ α ^ 2 * ∫ x, (s x - s₀) ^ 2 * ‖T v x‖ ^ 2 ∂μ := by
  rw [← T.norm_map (w - v), T.map_sub, NullConeClock.l2_distance_sq, ← integral_const_mul]
  apply integral_mono_ae
    (((Lp.memLp (T w)).sub (Lp.memLp (T v))).integrable_norm_pow two_ne_zero)
    (moment.const_mul _)
  filter_upwards [phase] with x hx
  change ‖T w x - T v x‖ ^ 2 ≤ _
  rw [hx, ← sub_one_mul, norm_mul, mul_pow]
  have point : ‖boostPhase α s₀ (s x) - 1‖ ^ 2 ≤ (α * (s x - s₀)) ^ 2 := by
    simpa only [boostPhase, Real.norm_eq_abs, sq_abs] using
      (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le
        (x := α * (s x - s₀))) 2)
  calc
    _ ≤ (α * (s x - s₀)) ^ 2 * ‖T v x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right point (sq_nonneg _)
    _ = _ := by ring
