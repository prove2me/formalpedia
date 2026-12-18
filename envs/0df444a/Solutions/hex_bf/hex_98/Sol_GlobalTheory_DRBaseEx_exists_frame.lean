-- Prove2me | solution 1 for GlobalTheory.DRBaseEx.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T06:38:07.769789+00:00
-- url     : https://prove2.me/submissions/ce82c309-7d1a-4504-85a8-132f85bae669

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_e4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteCurveArithModelClosure
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExists
import Definitions.hex_8c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LettersEquivFin
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatChartTop
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualEigOfHasDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_40.hex_ad.Thm_GlobalTheory_EtaVal_spMap_comp_spMap
import Theorems.hex_82.hex_87.Thm_GlobalTheory_FlagEmb_EigSpread_exists_stable_eigFrame
import Theorems.hex_2c.hex_04.Thm_GlobalTheory_Frames_FramedBaseChange_spMap_comp_spMap
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_LocM_IsFlagCl_exists_isMap
import Theorems.hex_1d.hex_2d.Thm_GlobalTheory_NeutralLevel_spMap_comp_spMap
import Theorems.hex_34.hex_f9.Thm_GlobalTheory_ProjAffineLoci_chart
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_3f.hex_4d.Thm_GlobalTheory_ShFam_EigSpread_exists_stable_eigFrame
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_57.hex_b2.Thm_GlobalTheory_SpecGroup_spMap_comp_spMap
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_3e.hex_95.Thm_GlobalTheory_ZH_MultInt_spMap_comp_spMap
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_6c.hex_82.Thm_GlobalTheory_ZM_SiegelArithFamily_spMap_comp_spMap
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.ShFam GlobalTheory.VB GlobalTheory.CxPts GlobalTheory.Toroidal Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.LieVB (omega unitSec dUnit)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRBaseEx
open Matrix GlobalTheory.HermFrame
open GlobalTheory.Twist (resM resM_resM resM_self)
open scoped ComplexOrder ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l}
  {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l}
variable {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)}
variable (G : ∀ σ', EigMet Z σ') {n : ℕ}
variable {G}
namespace GlobalTheory.DRBaseEx
theorem _root_.solution (w : gen Z) (U : (gen Z).Opens) (hw : w ∈ U) : ∃ (V : (gen Z).affineOpens) (φ : c.F →+* Γ(gen Z, V.1))
    (_ : EigFrame Z φ (LogKS.chart V ≫ genι Z)), w ∈ V.1 ∧ V.1 ≤ U ∧ LogKS.chart V ≫ genStr Z = spMap φ := by
  obtain ⟨V₀, hV₀, φ, F, hw₀, hφ, -⟩ := EigSpread.exists_stable_eigFrame _ _ _ _ _ _ _ _ Z w
  obtain ⟨V, hV, hwV, hle⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := V₀ ⊓ U) ⟨hw₀, hw⟩
  have h₀ : V ≤ V₀ := fun z hz => (hle hz).1
  have hρ : spMap (resG _ h₀) ≫ affPt hV₀ = LogKS.chart ⟨V, hV⟩ := spMap_affPt hV₀ hV h₀
  obtain ⟨F', -⟩ := F.exists_isMap (resG _ h₀) rfl (x' := LogKS.chart ⟨V, hV⟩ ≫ genι Z)
    (by rw [← hρ]; exact Category.assoc _ _ _)
  refine ⟨⟨V, hV⟩, _, F', hwV, fun z hz => (hle hz).2, ?_⟩
  rw [← hρ, Category.assoc, ← ReciprocityTheory.ChartRestriction.G.PullbackSections.spMap_comp_spMap]
  exact congrArg _ hφ
end GlobalTheory.DRBaseEx
