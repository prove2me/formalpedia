-- Prove2me | solution 1 for GlobalTheory.Frames.algebraic_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:59:22.021552+00:00
-- url     : https://prove2.me/submissions/54d8106d-16eb-4166-905c-9cf2ebdac60a

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralLatticeStructureUniqueStatement
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Theorems.hex_4c.hex_60.Thm_Formalism_L2_Pj_borChartF_of_cover
import Theorems.hex_0a.hex_10.Thm_Formalism_L2_Pj_evalWD_fr
import Theorems.hex_d9.hex_26.Thm_Formalism_L2_Pj_frChartF_of
import Theorems.hex_77.hex_47.Thm_Formalism_L2_Pj_intDiagUnit_of
import Theorems.hex_f8.hex_e4.Thm_Formalism_L2_Pj_unitIndep_of_charts
import Theorems.hex_48.hex_b5.Thm_Formalism_L2_Pj_wtAll_of_borChart
import Theorems.hex_a3.hex_d0.Thm_Formalism_L2_Pj_wtField_of_borChart
import Theorems.hex_9d.hex_3c.Thm_GlobalTheory_T_chartCoverF_of_sectionBaseChange
import Theorems.hex_2e.hex_0b.Thm_GlobalTheory_T_framedPoint_reduced_from_testRing
import Theorems.hex_18.hex_06.Thm_GlobalTheory_T_integralLattice_structure_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Frames
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
namespace GlobalTheory.Frames
theorem _root_.solution : Out.SecBaseChangeSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), FrChartF Xo c ∧ BorChartF Xo c ∧ EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) ∧ WtField Xo c ∧ IntDiagUnit Xo c ∧ UnitIndep Xo c ∧ ∀ (S : Type) [CommRing S] [Algebra c.F S], IsReduced S → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, ∀ (t : Ix Dw → Sˣ) (y y' : FrPt Xo c S), FrBor t y y' → evR Xo c f y' = wchar (ex Dw a n) t * evR Xo c f y := by
  intro hB E _ _ _ H Dw l Xo c

  have hTest := GlobalTheory.T.framedPoint_reduced_from_testRing hB E H Dw l Xo c
  have hCov := GlobalTheory.T.chartCoverF_of_sectionBaseChange hB E H Dw l Xo c
  have hLat := GlobalTheory.T.integralLattice_structure_unique E H Dw l Xo c
  have hFr : FrChartF Xo c := frChartF_of hCov
  have hBor : BorChartF Xo c := borChartF_of_cover hCov
  refine ⟨hFr, hBor, evalWD_fr hFr, wtField_of_borChart hBor, intDiagUnit_of hLat,
    unitIndep_of_charts hBor hLat, ?_⟩

  intro S _ _ hS a n f hf t y y' hy
  obtain ⟨hnat, hwt⟩ := hf
  exact wtAll_of_borChart hBor (ex Dw a n) hnat hwt S t y y' (hTest S y) (hTest S y') hy
end GlobalTheory.Frames
