-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_coordinate_sq_4dc0a2350278
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:39.854827+00:00
-- url     : https://prove2.me/submissions/7f1de259-3147-45fe-ba8c-8020108e3217

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_99.hex_96.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution : l2Norm (N := 1) 1 (x0 : MvPolynomial (Fin 2) ℂ) ^ 2 = 1 / 2 := by
  have h := fubiniStudy_l2Norm_monomial_sq (N := 1) (Finsupp.single 0 1)
  have hdeg : (Finsupp.single (0 : Fin 2) 1).degree = 1 := by simp
  have hX : (monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℂ)) = X 0 := rfl
  rw [hdeg, hX] at h
  rw [x0, h]
  simp [Fin.prod_univ_two]
end GroundTheory.Heights₂.Heights.CP
