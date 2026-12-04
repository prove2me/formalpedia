-- Prove2me | solution 1 for GlobalTheory.LevelPrimePoint.nval_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:21:01.317797+00:00
-- url     : https://prove2.me/submissions/cf414cb0-dd61-4fe0-bfea-7747feaddf9f

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_cf.hex_c1.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeMin
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_56.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinorStProdRange
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueTranslatePullbackEqGeneratorStatement
import Definitions.hex_8a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAlgClosedValuedFieldOverCompleteDVRStatement
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthBelowOneOfHodgeTateChartFormStatement
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsProductDataCopiesTrivialisationValuationStatement
import Definitions.hex_8b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointStatementsOnCopiesHoldStatement
import Definitions.hex_3d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyTateIsometryIntegralFramedPointChartStatement
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrime
import Theorems.hex_ee.hex_54.Thm_GlobalTheory_LevelPrimePoint_val_eq_vV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_24.Thm_Formalism_L2_Pj_nval_mul
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
open GlobalTheory GlobalTheory.LevelPrimePoint
namespace GlobalTheory.LevelPrimePoint
theorem _root_.solution (T : CDVR) (ϖ : T.V) (hϖ : Irreducible ϖ) (F : Type) [Field F] [Algebra T.Fr F]
    (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v) (ε : F) (hε : 0 ≤ v ε) (A x : T.Fr) (ρ : ℚ)
    (h : v (ε * algebraMap T.Fr F A * algebraMap T.Fr F x) ≤ (ρ : WithTop ℚ)) (B : ℝ) (hB : (ρ : ℝ) ≤ B) (e : ℕ) :
    nval T.V e x + nval T.V e A ≤ ((B / e : ℝ) : EReal) := by
  rw [_root_.mul_assoc, ← map_mul, v.map_mul] at h
  have h1 : v (algebraMap T.Fr F (A * x)) ≤ (ρ : WithTop ℚ) := (le_add_of_nonneg_left hε).trans h
  have h0 : A * x ≠ 0 := by
    intro h0
    rw [h0, map_zero, v.map_zero] at h1
    exact WithTop.not_top_le_coe _ h1
  rw [val_eq_vV T ϖ hϖ F v hv _ h0, WithTop.coe_le_coe] at h1
  rw [add_comm, ← nval_mul, nval_of_ne h0, EReal.coe_le_coe_iff]
  refine div_le_div_of_nonneg_right (le_trans ?_ hB) (Nat.cast_nonneg e)
  exact_mod_cast h1
end GlobalTheory.LevelPrimePoint
