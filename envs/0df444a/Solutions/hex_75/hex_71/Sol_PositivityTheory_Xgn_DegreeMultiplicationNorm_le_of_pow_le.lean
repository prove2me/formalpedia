-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.le_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:51.486269+00:00
-- url     : https://prove2.me/submissions/e8587dcb-5bfc-48ae-98b0-fa76908519e9

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open NumberField
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution {A B K : ℕ} (hB : 1 ≤ B) (h : ∀ k, A ^ k ≤ K * B ^ k) : A ≤ B := by
  by_contra hlt
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : (1 : ℝ) < A / B := (one_lt_div hB').2 (by exact_mod_cast not_le.1 hlt)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K : ℝ) h1
  rw [div_pow, lt_div_iff₀ (pow_pos hB' k)] at hk
  exact absurd (h k) (not_le.2 (by exact_mod_cast hk))
end PositivityTheory.Xgn.DegreeMultiplicationNorm
