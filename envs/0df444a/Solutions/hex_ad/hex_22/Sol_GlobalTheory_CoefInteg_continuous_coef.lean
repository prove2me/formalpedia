-- Prove2me | solution 1 for GlobalTheory.CoefInteg.continuous_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:58.751286+00:00
-- url     : https://prove2.me/submissions/f054ac84-ee10-4960-aa19-d7c66b033c3d

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyWeilMatrixCoeffFinitePointInvariant
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_4e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffAdelicIsotropicPart
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_46.hex_2b.Thm_GlobalTheory_FinTranslate_continuous_symplOH
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_1b.hex_93.Thm_GlobalTheory_HeisOrtho_norm_heisO
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_OrientedHeis_theta_bounded
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_44.hex_92.Thm_GlobalTheory_Size_integrableOn_mul_conj
import Theorems.hex_f6.hex_e8.Thm_GlobalTheory_Size_measure_dom
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_c1.hex_de.Thm_GlobalTheory_ThetaSquare_norm_heisO
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefInteg
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open GlobalTheory.Ker (ipO)
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {μ : Measure (WO V W)} {𝓕 : Set (WO V W)}
namespace GlobalTheory.CoefInteg
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL W V) 𝓕 μ)
    {f g : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) (hg : IsThetaFunO ψ V W g) {X : Type} [TopologicalSpace X]
    [FirstCountableTopology X] {A : X → WO V W} (hA : Continuous A) :
    Continuous fun x => ipO μ 𝓕 (heisO ψ V W (A x) f) g := by
  have : IsFiniteMeasure (μ.restrict 𝓕) := isFiniteMeasure_restrict.2 (GlobalTheory.Size.measure_dom hμ h𝓕).2
  obtain ⟨a, ha⟩ := theta_bounded hψ hf
  obtain ⟨b, hb⟩ := theta_bounded hψ hg
  have h0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  refine continuous_of_dominated (bound := fun _ => a * b)
    (fun x => (GlobalTheory.Size.integrableOn_mul_conj hψ hμ h𝓕 (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hf _) hg).aestronglyMeasurable)
    (fun x => .of_forall fun w => ?_) (integrable_const _) (.of_forall fun w => ?_)
  · rw [norm_mul, Complex.norm_conj, GlobalTheory.ThetaSquare.norm_heisO hψ]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) h0
  · refine Continuous.mul (Continuous.mul ?_ ?_) continuous_const
    · exact hψ.1.1.comp (continuous_symplOH continuous_const hA)
    · exact hf.cont.comp (continuous_const.add hA)
end GlobalTheory.CoefInteg
