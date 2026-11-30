-- Prove2me | solution 1 for GlobalTheory.ZV.Example.vAmp_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:08.780417+00:00
-- url     : https://prove2.me/submissions/13b7d6c0-10e9-44e2-b859-013381921f6d

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ed.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_H0IsIffNonemptyLinearEquiv
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_ProjSpace_Model_exists_formOn
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_61.hex_bb.Thm_GlobalTheory_ProjSpace_resG_formOn
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZV
variable {K : Type} [Field K] {X Y : Scheme.{0}}
open GlobalTheory.ZV.Example
open GlobalTheory.ProjSpace MvPolynomial
namespace GlobalTheory.ZV.Example
theorem _root_.solution (N : ℕ) : VAmp (PSpace.str K N) (O1 K N) (coord K N) := by
  refine ⟨iSup_nonzeroLocus_coord K N, fun i => ?_⟩
  have hU : Out.nonzeroLocus (coord K N i) = chart K N i := nonzeroLocus_coord K N i
  refine ⟨hU ▸ isAffineOpen_chart K N i, ratioOn _ i hU.le, fun j k => ?_, fun f => ?_⟩
  · exact (ratioOn_mul_ratioOn (hi := inf_le_right) (hj := inf_le_left.trans hU.le)).symm.trans (mul_comm _ _)
  · obtain ⟨n, F, hF, h⟩ := ProjSpace.Model.exists_formOn i (resG _ hU.ge f)
    refine ⟨F, ?_⟩
    have e : f = resG _ hU.le (resG _ hU.ge f) := ((AbLaw.rs_rs _ _ f).trans (AbLaw.rs_self _ f)).symm
    rw [e, h, resG_formOn, formOn_eq_aeval]
    rfl
end GlobalTheory.ZV.Example
