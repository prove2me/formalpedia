-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.norm_AdL_aT_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:31.887434+00:00
-- url     : https://prove2.me/submissions/3e2ab8b1-f0df-49dd-889c-d18e03375a2f

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_9d.hex_15.Thm_GroundTheory_Automorphic_ArchWhittaker_norm_aT_le
import Theorems.hex_46.hex_7c.Thm_GroundTheory_Automorphic_ArchWhittaker_aT_inv
import Theorems.hex_94.hex_5e.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_Ad_GL2
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (t : ℝ) : ‖hGL2.AdL (aT t)⁻¹‖ ≤ Real.exp (2 * |t|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun X => ?_
  rw [IsExpLieAlgebra.AdL_apply]
  show ‖((hGL2.Ad (aT t)⁻¹ X : gl2) : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ _ * ‖(X : Matrix (Fin 2) (Fin 2) ℝ)‖
  rw [coe_Ad_GL2, inv_inv, aT_inv]
  calc ‖(((aT (-t) : FiltrationCocycleLiftCriterion) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ) *
        (((aT t : FiltrationCocycleLiftCriterion) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖
      ≤ ‖(((aT (-t) : FiltrationCocycleLiftCriterion) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖(X : Matrix (Fin 2) (Fin 2) ℝ)‖ *
        ‖(((aT t : FiltrationCocycleLiftCriterion) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ Real.exp |t| * ‖(X : Matrix (Fin 2) (Fin 2) ℝ)‖ * Real.exp |t| := by
        gcongr
        · have := norm_aT_le (-t); rwa [abs_neg] at this
        · exact norm_aT_le t
    _ = Real.exp (2 * |t|) * ‖(X : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
        rw [mul_comm _ (Real.exp |t|), ← mul_assoc, ← Real.exp_add]; ring_nf
end GroundTheory.Automorphic.ArchWhittaker
