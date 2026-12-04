-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.norm_whittakerOne_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:41.323489+00:00
-- url     : https://prove2.me/submissions/fd1778fb-11dc-4a32-b936-ceca873cafe4

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : normOneGL K n → ℂ} {B : ℝ} (hB : ∀ y, ‖ϕ y‖ ≤ B)
    (x : normOneGL K n) : ‖whittakerOne ϕ x‖ ≤ B := by
  unfold whittakerOne
  have h := norm_setIntegral_le_of_norm_le_const (μ := vecMeasure K (Pos n))
    (s := vecDomain K (Pos n)) (C := B)
    (f := fun X => ϕ (uOne X * x) * (GroundTheory.Global.adelicChar K (-supSum 0 X) : ℂ))
    (by rw [vecMeasure_vecDomain]; exact ENNReal.one_lt_top) fun X _ => by
      rw [norm_mul, Circle.norm_coe, mul_one]; exact hB _
  rwa [measureReal_def, vecMeasure_vecDomain, ENNReal.toReal_one, mul_one] at h
end GroundTheory.Automorphic.MultiplicityOne
