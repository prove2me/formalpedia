-- Prove2me | solution 1 for DeGiorgi.moserPosPartWitness_restrict_grad_zero_on_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:04.548087+00:00
-- url     : https://prove2.me/submissions/271c3ff9-cc3a-4df0-85e2-fbe5029df9ec

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_ae.hex_64.Thm_DeGiorgi_moserPosPartWitnessUnitBall_grad_zero_on_nonpos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ Metric.ball (0 : E) 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      u x ≤ 0 →
        ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x = 0 := by
  have hbig :
      ∀ᵐ x ∂(volume.restrict Ω),
        u x ≤ 0 →
          (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x = 0 := by
    exact ae_restrict_of_ae_restrict_of_subset hsub <|
      moserPosPartWitnessUnitBall_grad_zero_on_nonpos (d := d) (u := u) hu1
  filter_upwards [hbig] with x hx hxnonpos
  exact hx hxnonpos
end DeGiorgi
