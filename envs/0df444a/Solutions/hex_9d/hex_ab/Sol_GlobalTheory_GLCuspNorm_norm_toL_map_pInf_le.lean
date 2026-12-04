-- Prove2me | solution 1 for GlobalTheory.GLCuspNorm.norm_toL_map_pInf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:49.18728+00:00
-- url     : https://prove2.me/submissions/b50f07fc-cf2d-4a3b-ad54-e0b5d3401b5f

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_81.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLe
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_GLCuspNorm_norm_pInf_le
import Theorems.hex_bd.hex_fe.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archMat_apply
import Theorems.hex_7b.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_entry_le_norm_archMatrix
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GLCuspNorm
namespace GlobalTheory.GLCuspNorm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ c : ℝ, 0 ≤ c ∧
    ∀ M : Matrix (Fin a) (Fin a) (Ad E),
      ‖toL (M.map (pInf E))‖ ≤ c * ‖GroundTheory.Automorphic.CuspidalSpectrum.archMat E a M‖ := by
  intro E _ _ _ a
  refine ⟨1, zero_le_one, fun M => ?_⟩
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  refine (norm_pInf_le E (M i j)).trans ?_
  rw [← GroundTheory.Automorphic.CuspidalSpectrum.archMat_apply]
  exact GroundTheory.Automorphic.CuspidalSpectrum.norm_entry_le_norm_archMatrix _ i j
end GlobalTheory.GLCuspNorm
