-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCoord.coord_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:48.109196+00:00
-- url     : https://prove2.me/submissions/44e2cb0f-29a4-4d5c-aaae-0e502f81a52e

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_15.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbits
import Theorems.hex_ef.hex_23.Thm_GlobalTheory_CompanionTheory_RSCoord_isClosed_bo
import Theorems.hex_d0.hex_85.Thm_GlobalTheory_CompanionTheory_RSCoord_inner_eq
import Theorems.hex_f8.hex_24.Thm_GlobalTheory_CompanionTheory_RSCoord_surj_mulMap
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_29.hex_9f.Thm_GroundTheory_Automorphic_HaarSK_exists_lintegral_eq
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact adelicBorel)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCoord
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSCoord
theorem _root_.solution (μ : Measure G2) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (mK : Measure KA) [mK.IsHaarMeasure]
    [IsProbabilityMeasure mK] : ∃ C, Coord μ mK C := by
  haveI : LocallyCompactSpace G2 := AdelicGLn.locallyCompactSpace ℚ 2
  obtain ⟨c, hc0, hc⟩ := HaarSK.exists_lintegral_eq μ isClosed_bo Reduction.isCompact_maxCompact surj_mulMap
    (nu.map eB) mK
  exact ⟨c, hc0, fun F hF => (hc F hF).trans (congrArg _ (inner_eq mK F hF))⟩
end GlobalTheory.CompanionTheory.RSCoord
