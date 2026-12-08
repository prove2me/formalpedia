-- Prove2me | solution 1 for GlobalTheory.HeisTaylor.tendsto_word_rem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:34:58.832481+00:00
-- url     : https://prove2.me/submissions/79c245e7-3394-42b1-b938-81110006577c

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
import Theorems.hex_a6.hex_5f.Thm_GlobalTheory_HeisTaylor_supN_add_le
import Theorems.hex_d8.hex_73.Thm_GlobalTheory_HeisTaylor_supN_smul
import Theorems.hex_28.hex_09.Thm_GlobalTheory_HeisTaylor_theta_rem
import Theorems.hex_d2.hex_22.Thm_GlobalTheory_HeisTaylor_tendsto_supN_rem
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_HeisTaylor_eq_zero_of_tendsto
import Theorems.hex_bb.hex_32.Thm_GlobalTheory_HeisTaylor_word_smul
import Theorems.hex_34.hex_ae.Thm_GlobalTheory_HeisTaylor_word_add
import Theorems.hex_0f.hex_5f.Thm_GlobalTheory_HeisTaylor_tendsto_word_heisO
import Theorems.hex_af.hex_ca.Thm_GlobalTheory_HeisTaylor_der_rem
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_OrientedHeis_isRealDir_lineAt
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_c7.hex_00.Thm_GlobalTheory_OrientedHeis_theta_sub
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Size_theta_word
import Theorems.hex_34.hex_e3.Thm_GlobalTheory_Size_wordAct_append
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.HeisTaylor
open GlobalTheory.OrientedHeis GlobalTheory.Size
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
namespace GlobalTheory.HeisTaylor
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {L : ℝ →+ WO S T} (hL : IsRealDir T S L)
    (l : List (D.what₂.Tau × Fin T.rank × Fin S.rank × Bool)) : ∀ {f : WO S T → ℂ}, IsThetaFunO ψ S T f →
    Filter.Tendsto (fun t : ℝ => supN (wordAct (heisDer ψ θ) l (rem ψ L t f))) (𝓝[≠] 0) (𝓝 0) := by
  have hL0 : Filter.Tendsto L (𝓝[≠] 0) (𝓝 0) := by
    have := (hL.1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [map_zero] at this
  have step : ∀ (l : List (D.what₂.Tau × Fin T.rank × Fin S.rank × Bool)) (c : ℂ) {f g : WO S T → ℂ},
      IsThetaFunO ψ S T f → IsThetaFunO ψ S T g →
      Filter.Tendsto (fun t : ℝ => supN (wordAct (heisDer ψ θ) l (rem ψ L t g))) (𝓝[≠] 0) (𝓝 0) →
      Filter.Tendsto (fun t : ℝ => supN (wordAct (heisDer ψ θ) l (rem ψ L t g + c • (heisO ψ S T (L t) f - f))))
        (𝓝[≠] 0) (𝓝 0) := by
    intro l c f g hf hg h
    have ht := h.add (ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) ((tendsto_word_heisO hψ hθ l hf).comp hL0)
      (Or.inr enorm_ne_top))
    rw [mul_zero, add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) fun t => ?_
    beta_reduce
    rw [word_add hψ hθ l (theta_rem hθ hψ hL hg t)
      (theta_smul _ (theta_sub (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hf _) hf)), word_smul]
    refine (supN_add_le _ _).trans ?_
    rw [supN_smul]
    rfl
  induction l using List.reverseRecOn with
  | nil => exact fun hf => tendsto_supN_rem hθ hψ hL hf
  | append_singleton l a ih =>
    intro f hf
    have ha : IsThetaFunO ψ S T (heisDer ψ θ a f) := theta_word hψ hθ [a] hf
    have h0 := eq_zero_of_tendsto hθ hψ (isRealDir_lineAt hθ a.1
      (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1))) (theta_rem hθ hψ hL hf)
      (tendsto_supN_rem hθ hψ hL hf)
      ((step [] (ccA θ a (L 1)) hf ha (tendsto_supN_rem hθ hψ hL ha)).congr'
        (eventually_nhdsWithin_of_forall fun t ht => congrArg supN (der_rem hψ hθ hL a hf ht).symm))
    refine (step l (ccA θ a (L 1)) hf ha (ih ha)).congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    beta_reduce
    rw [← der_rem hψ hθ hL a hf ht, h0, sub_zero, wordAct_append]
    rfl
end GlobalTheory.HeisTaylor
