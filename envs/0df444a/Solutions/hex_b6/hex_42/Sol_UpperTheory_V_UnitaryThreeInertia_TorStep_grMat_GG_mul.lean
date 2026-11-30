-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.grMat_GG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:15:25.082269+00:00
-- url     : https://prove2.me/submissions/e150dc9c-7355-437d-8c4d-73ce4fcfb9fa

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_ca.hex_ce.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_theta_apply
import Theorems.hex_b3.hex_c6.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_mul
import Theorems.hex_e8.hex_86.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
variable {O : Type} [CommRing O] [Algebra O R] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution [Finite R] {z w : GG 3 R} (hz : GrMat 𝒜 z.mat) (hw : GrMat 𝒜 w.mat) :
    GrMat 𝒜 (z * w).mat := by
  unfold GG.mat
  rw [SemidirectProduct.mul_left, Units.val_mul]
  refine grMat_mul 𝒜 hz ?_
  rcases Int.units_eq_one_or z.right with h | h
  · rw [h, sgnAct_one]; exact hw
  · rw [h, sgnAct_neg_one]
    intro a b
    rw [theta_apply]
    have : wt a b = wt b.rev a.rev := by fin_cases a <;> fin_cases b <;> rfl
    rw [this]
    exact grMat_inv 𝒜 hw _ _
end UpperTheory.V.UnitaryThreeInertia.TorStep
