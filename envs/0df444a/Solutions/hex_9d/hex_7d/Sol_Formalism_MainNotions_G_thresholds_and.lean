-- Prove2me | solution 1 for Formalism.MainNotions.G.thresholds_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:10.024405+00:00
-- url     : https://prove2.me/submissions/4cdcf557-e3e7-48ea-9c37-24c5b9111a95

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
open Formalism.BasicNotions
namespace Formalism.MainNotions.G
theorem _root_.solution {P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (hP : flipOneThree.TransportedAlt P) (hQ : flipOneThree.TransportedAlt Q) :
    flipOneThree.TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc =>
      P C0 CYb Cde Ck CD Cb CE1 CE2 Cc ∧ Q C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro Cc hCc
  obtain ⟨A0, hA0, hP⟩ := hP Cc hCc
  obtain ⟨B0, _, hQ⟩ := hQ Cc hCc
  refine ⟨max A0 B0, lt_max_of_lt_left hA0, fun C0 hC0 => ?_⟩
  obtain ⟨A1, hA1, hP⟩ := hP C0 (le_trans (le_max_left _ _) hC0)
  obtain ⟨B1, _, hQ⟩ := hQ C0 (le_trans (le_max_right _ _) hC0)
  refine ⟨max A1 B1, lt_max_of_lt_left hA1, fun CE1 CE2 h1 h2 => ?_⟩
  obtain ⟨A2, hA2, hP⟩ := hP CE1 CE2 (le_trans (le_max_left _ _) h1) (le_trans (le_max_left _ _) h2)
  obtain ⟨B2, _, hQ⟩ := hQ CE1 CE2 (le_trans (le_max_right _ _) h1) (le_trans (le_max_right _ _) h2)
  refine ⟨max A2 B2, lt_max_of_lt_left hA2, fun CYb Cde Ck CD Cb a1 a2 a3 a4 a5 => ?_⟩
  exact ⟨hP CYb Cde Ck CD Cb (le_trans (le_max_left _ _) a1) (le_trans (le_max_left _ _) a2)
      (le_trans (le_max_left _ _) a3) (le_trans (le_max_left _ _) a4) (le_trans (le_max_left _ _) a5),
    hQ CYb Cde Ck CD Cb (le_trans (le_max_right _ _) a1) (le_trans (le_max_right _ _) a2)
      (le_trans (le_max_right _ _) a3) (le_trans (le_max_right _ _) a4) (le_trans (le_max_right _ _) a5)⟩
end Formalism.MainNotions.G
