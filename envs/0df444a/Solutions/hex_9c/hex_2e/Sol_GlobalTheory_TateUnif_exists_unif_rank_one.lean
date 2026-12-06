-- Prove2me | solution 1 for GlobalTheory.TateUnif.exists_unif_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:08.363816+00:00
-- url     : https://prove2.me/submissions/8c30bb8d-2fc4-4bd8-810f-ab058016ec8b

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_5f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyLinearEquivOfRel
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_c8.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataUniformisationUnconditionaStatement
import Definitions.hex_73.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeriesStatement
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_T_exists_degenerationData_uniformisation_unconditional
import Theorems.hex_49.hex_a7.Thm_GlobalTheory_T_exists_rank_one_nonproper_power_series
import Theorems.hex_be.hex_47.Thm_GlobalTheory_TateUnif_isProper_of_subsingleton
import Theorems.hex_62.hex_b5.Thm_GlobalTheory_TateUnif_rank_add_dim
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TateUnif
theorem solution : ∃ (A : PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℚ))))) (G : Over (Spec (CommRingCat.of (PowerSeries ℚ)))) (_ : GrpObj G) (_ : IsCommMonObj G) (D : DegData (PowerSeries ℚ) (IsLocalRing.maximalIdeal (PowerSeries ℚ))) (_ : Unif (IsLocalRing.maximalIdeal (PowerSeries ℚ)) D A G), IsSemiAbelian G ∧ A.g = 1 ∧ Module.finrank ℤ D.toPre.X = 1 ∧ D.toPre.P.g = 0 := by
  obtain ⟨A, G, _, _, s, hA, -, hnp⟩ := GlobalTheory.T.exists_rank_one_nonproper_power_series
  obtain ⟨D, U, -⟩ := GlobalTheory.T.exists_degenerationData_uniformisation_unconditional (PowerSeries ℚ) A G s
  have hR : AdmBase (PowerSeries ℚ) (IsLocalRing.maximalIdeal (PowerSeries ℚ)) :=
    ⟨inferInstance, inferInstance, inferInstance, s.cdvr.2.1⟩
  have h := rank_add_dim hR s.semi U
  have h0 : Module.finrank ℤ D.toPre.X ≠ 0 := fun h0 => by
    have : Subsingleton D.toPre.X := Module.finrank_zero_iff.1 h0
    exact hnp (isProper_of_subsingleton (U.gt 0))
  exact ⟨A, G, inferInstance, inferInstance, D, U, s.semi, hA, by omega, by omega⟩
