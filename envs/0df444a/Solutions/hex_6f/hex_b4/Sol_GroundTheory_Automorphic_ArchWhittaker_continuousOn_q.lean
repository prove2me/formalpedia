-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.continuousOn_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:43.750129+00:00
-- url     : https://prove2.me/submissions/b49c8542-0014-4a28-943a-c323762c33c4

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
variable {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
  (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {θ : ℝ} (hψ : HasDerivAt ψ (I * θ) 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (θ : ℝ) (A B : ℂ) :
    ContinuousOn (fun y : ℝ => (((θ ^ 2 : ℝ) : ℂ) + A / y + B / y ^ 2)) (Ioi 0) := by
  have hc : ContinuousOn (fun y : ℝ => (y : ℂ)) (Ioi 0) := Complex.continuous_ofReal.continuousOn
  refine (continuousOn_const.add (continuousOn_const.div hc fun y hy => ?_)).add
    (continuousOn_const.div (hc.pow 2) fun y hy => ?_)
  · exact_mod_cast (ne_of_gt hy)
  · exact pow_ne_zero 2 (by exact_mod_cast (ne_of_gt hy))
end GroundTheory.Automorphic.ArchWhittaker
