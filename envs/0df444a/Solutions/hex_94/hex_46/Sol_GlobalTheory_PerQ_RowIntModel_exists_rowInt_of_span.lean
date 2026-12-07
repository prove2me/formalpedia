-- Prove2me | solution 1 for GlobalTheory.PerQ.RowIntModel.exists_rowInt_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:11.254511+00:00
-- url     : https://prove2.me/submissions/4237fc63-0c6a-4f13-963a-d4ebccae19c1

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Theorems.hex_54.hex_0d.Thm_GlobalTheory_PerQ_RowIntModel_rowVal_of_mem_carrier
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_79.hex_b9.Thm_Formalism_MainNotions_DIV_Ev_ge
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_3e.hex_48.Thm_GlobalTheory_Mem_Col2_TrueColsTest_fits
import Theorems.hex_54.hex_45.Thm_GlobalTheory_Mem_Col2_TrueColsTest_ipC_herm
import Theorems.hex_dc.hex_77.Thm_GlobalTheory_Mem_Col2_TrueColsTest_ipC_pos
import Theorems.hex_6d.hex_29.Thm_GlobalTheory_Mem_Col2_TrueColsTest_later
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_Mem_DivInhab_exists_divStage
import Theorems.hex_1e.hex_53.Thm_GlobalTheory_Mem_GJInhab_nonempty_stage
import Theorems.hex_23.hex_90.Thm_GlobalTheory_Mem_GaloisStage_exists_nStage_adapt
import Theorems.hex_30.hex_51.Thm_GlobalTheory_Mem_SStageInhab_nonempty_sStage
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_Mem_StagesInhab_ipC_pos
import Theorems.hex_26.hex_26.Thm_GlobalTheory_Mem_locStage_inhabited
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.RowIntModel
open GlobalTheory.PerQ
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
open GlobalTheory.Mem.Col2.TrueColsTest
namespace GlobalTheory.PerQ.RowIntModel
theorem _root_.solution (hB : StagesInhab.HasLetters B.toPre)
   (hspan : ∀ a, Submodule.span ℂ {G : (I.per l B.u₀ a).Mt | RowVal I l B.u₀ a G} = ⊤) : ∃ Z, RowInt I l Z := by
  obtain ⟨Z0⟩ := later l hB
  obtain ⟨Del, letter, hD, hinj, gap, hu⟩ := hB
  let W0 := RowsRestModel.model (fits l) 1 1 1
  have key : ∀ a, ∃ s : Finset (W0.Amb a), Submodule.span ℂ (s : Set (W0.Amb a)) = ⊤ ∧ ∀ v ∈ s, RowVal I l B.u₀ a ((W0.eMtTw B.u₀ a).symm v) := by
    intro a
    have h1 : Submodule.span ℂ {v : W0.Amb a | RowVal I l B.u₀ a ((W0.eMtTw B.u₀ a).symm v)} = ⊤ := by
      have h0 : Submodule.span ℂ {G : ((I.cols l).PTw B.u₀ a).Mt | RowVal I l B.u₀ a G} = ⊤ := hspan a
      have := congrArg (Submodule.map (W0.eMtTw B.u₀ a).toLinearMap) h0
      rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at this
      refine eq_top_iff.2 (this.ge.trans (Submodule.span_mono ?_))
      rintro _ ⟨G, hG, rfl⟩
      show RowVal I l B.u₀ a ((W0.eMtTw B.u₀ a).symm (W0.eMtTw B.u₀ a G))
      rw [LinearEquiv.symm_apply_apply]; exact hG
    obtain ⟨s, hs1, hs2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (h1 ▸ Module.Finite.fg_top)
    exact ⟨s, (hs2.symm.trans h1), fun v hv => hs1 hv⟩
  choose s hs hv using key
  let W := rowsRestOfSpanning I l W0 s hs
  obtain ⟨L⟩ := locStage_inhabited
  obtain ⟨N, -⟩ := GaloisStage.exists_nStage_adapt B _ W L
  obtain ⟨V, -⟩ := DivInhab.exists_divStage B _ (GaloisStage.adapt W)
  obtain ⟨S⟩ := SStageInhab.nonempty_sStage B _ (GaloisStage.adapt W) Del hD gap letter hinj hu
    (fun u x _ y _ => ipC_herm l u x y) (fun u x hx h => ipC_pos l u x hx h) (show 1 ≤ 2 * 1 by omega)
  obtain ⟨G⟩ := GJInhab.nonempty_stage B (I.cols l)
  exact ⟨⟨GaloisStage.adapt W, V, S, N, G⟩, fun u F hF => rowVal_of_mem_carrier I l W0 (I.cols l).mu0 ⟨s _, hs _⟩ (hv _) F hF,
    fun u a F hF => rowVal_of_mem_carrier I l W0 (show (I.cols l).Tup from a) ⟨s _, hs _⟩ (hv _) F hF⟩
end GlobalTheory.PerQ.RowIntModel
