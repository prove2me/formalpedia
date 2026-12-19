-- Prove2me | solution 1 for GlobalTheory.FinalJoin2.exists_full_runHolds_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T07:13:29.655064+00:00
-- url     : https://prove2.me/submissions/87af9cd3-cb5c-4406-bc35-dda8dc25e852

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTopOfCore
import Definitions.hex_59.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHoldsStatement
import Definitions.hex_bc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLawsStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtensionStatement
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullRunHoldsOfCore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_cc.hex_93.Thm_GlobalTheory_FinalJoin_exists_top_of_core
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_LongNoCommonZero_full
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_50.hex_98.Thm_GlobalTheory_T_exists_full_data_extension
import Theorems.hex_91.hex_55.Thm_GlobalTheory_T_exists_threshold_run_holds
import Theorems.hex_4a.hex_19.Thm_GlobalTheory_T_parameters_ok_of_laws
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.FinalJoin2
theorem _root_.solution : ∃ x₀ : ℝ → ℝ → ℝ, ∀ (D : D7) (J : CoreJ D) (EX : ErrX D), LawsJ J → LawsCore J.toCore → J.Q.Canon → (∀ j, 1 ≤ (J.Q.Dw j).p + (J.Q.Dw j).q) → HalfEX J.toCore EX → OKPsi D → ∃ T : Top D, LawsP T ∧ T.toCore = J.toCore ∧ ∀ (p : ℕ) (hK : FieldOK0 D p) (P : HeightOneSpectrum (𝓞 D.host.K)), ((p : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal → ∀ xi, XiOK D p xi → ∃ (dd : ∀ j n, DeltaDat (T.Q.Xo j) T.Q.c n) (TF : Full D) (hF : LawsFull TF), TF.toTop = { T with dδ := dd } ∧ TF.J = J ∧ TF.xi = xi ∧ TF.half₂ = (P.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) ∧ (∀ j, InR D j → GlobalTheory.FormTies.OneCover TF.toTop j ∧ ∀ n, (TF.dδ j n).pd = p) ∧ (∀ j, InR D j → ParOK TF.toTop EX p j) ∧ RunHolds x₀ hF.p hK.full.1 EX p := by
  obtain ⟨x₀, hrun⟩ := GlobalTheory.T.exists_threshold_run_holds
  refine ⟨x₀, fun D J EX hJ hJc hcan hpos hH hk => ?_⟩
  obtain ⟨T, hT, hTc⟩ := GlobalTheory.FinalJoin.exists_top_of_core D J.toCore hJc hpos hk
  have hTH : HalfEX T.toCore EX := by rw [hTc]; exact hH
  have hTcan : T.toCore.Q.Canon := by rw [hTc]; exact hcan
  refine ⟨T, hT, hTc, fun p hK P hP xi hxi => ?_⟩
  obtain ⟨dd, TF, hF, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.exists_full_data_extension D J T hJ hT hTc hTcan p hK P hP xi hxi
  have hH' : HalfEX TF.toTop.toCore EX := by rw [h1]; exact hTH
  have hpar : ∀ j, InR D j → ParOK TF.toTop EX p j :=
    GlobalTheory.T.parameters_ok_of_laws D TF.J TF.toTop EX p hF.j hF.p hF.sh rfl hF.canon hK hH'
      (fun j hj n => ⟨hF.lvA j hj n, (h5 j hj).2 n⟩)
  exact ⟨dd, TF, hF, h1, h2, h3, h4, h5, hpar, hrun D TF.toTop hF.p hK.full.1 EX p hpar⟩
end GlobalTheory.FinalJoin2
