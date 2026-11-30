-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_supNorm_eq_zero_iff_a8162d9c83bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:45.996836+00:00
-- url     : https://prove2.me/submissions/b6fd373d-506b-4371-b5e6-106ac8b36dd4

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_86.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_nonneg_2b93670d7230
import Theorems.hex_35.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_supNorm_5e327f6ee7e3
import Theorems.hex_13.hex_51.Thm_P2M_GroundTheory_Heights__Heights_CP_eq_zero_of_fsNormPoly_809c0680887a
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
theorem _root_.solution {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    supNorm (N := N) n P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    refine eq_zero_of_fsNormPoly (N := N) hP fun x => le_antisymm ?_ (fsNormPoly_nonneg _ _ _)
    exact h0 ▸ fsNormPoly_le_supNorm hP x
  · rintro rfl
    simp [supNorm, fsNormPoly]
end GroundTheory.Heights₂.Heights.CP
