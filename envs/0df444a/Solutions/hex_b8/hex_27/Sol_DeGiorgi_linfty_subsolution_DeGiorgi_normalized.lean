-- Prove2me | solution 1 for DeGiorgi.linfty_subsolution_DeGiorgi_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:42:40.360687+00:00
-- url     : https://prove2.me/submissions/5a058673-84b9-4205-b942-9f8dc167c14e

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_8a.hex_2c.Thm_DeGiorgi_linfty_subsolution_DeGiorgi
import Theorems.hex_84.hex_1c.Thm_DeGiorgi_C_DeGiorgi_subsolution_le_normalized

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        C_DeGiorgi_subsolution_normalized d *
          A.1.Λ ^ ((d : ℝ) / 4) *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hsqrt_nonneg : 0 ≤ Real.sqrt I₀ := Real.sqrt_nonneg I₀
  have hconst :
      C_DeGiorgi_subsolution d A.1 * Real.sqrt I₀ ≤
        C_DeGiorgi_subsolution_normalized d *
          A.1.Λ ^ ((d : ℝ) / 4) * Real.sqrt I₀ :=
    mul_le_mul_of_nonneg_right
      (C_DeGiorgi_subsolution_le_normalized (d := d) A) hsqrt_nonneg
  filter_upwards [linfty_subsolution_DeGiorgi (d := d) hd A.1 hsub hposInt] with x hx
  exact le_trans hx hconst
end DeGiorgi
