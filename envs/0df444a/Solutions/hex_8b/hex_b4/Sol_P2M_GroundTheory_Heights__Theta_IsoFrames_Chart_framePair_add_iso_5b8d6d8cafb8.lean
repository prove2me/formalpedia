-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_iso_5b8d6d8cafb8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:48:44.933404+00:00
-- url     : https://prove2.me/submissions/a0690e44-46a2-4a8f-b366-ad499b52f6f2

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Theorems.hex_f6.hex_d3.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_right_e6cfd6c4c94c
import Theorems.hex_23.hex_a0.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_right_d6870daa3afd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {H : Matrix ι ι E}
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution {Z : Matrix ι (Fin p) (R ⊗[K] E)} (hZ : gram K E R H Z = 0)
    (X : Matrix ι (Fin p) (R ⊗[K] E)) (d : Matrix (Fin p) (Fin p) (R ⊗[K] E)) :
    framePair K E R H Z (X + Z * d) = framePair K E R H Z X := by
  rw [framePair_add_right, framePair_mul_right, show framePair K E R H Z Z = gram K E R H Z from rfl,
    hZ, Matrix.zero_mul, add_zero]
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
