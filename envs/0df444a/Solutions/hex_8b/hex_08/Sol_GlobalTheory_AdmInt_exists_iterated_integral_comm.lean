-- Prove2me | solution 1 for GlobalTheory.AdmInt.exists_iterated_integral_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:12.157491+00:00
-- url     : https://prove2.me/submissions/5327c32c-9674-41c9-bb3d-bcb7faae53a0

import Mathlib
import Definitions.hex_72.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBoundsStatement
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBoundsStatement
import Definitions.hex_8d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBoundsStatement
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuousStatement
import Definitions.hex_6d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBoundStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleIntegralInterchange
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_89.hex_e3.Thm_GlobalTheory_T_schwartz_continuous_of_seminorm_bounds
import Theorems.hex_1b.hex_f9.Thm_GlobalTheory_T_schwartz_integral_eq_of_bounds
import Theorems.hex_b9.hex_79.Thm_GlobalTheory_T_schwartz_integral_of_integrable_bounds
import Theorems.hex_8c.hex_a4.Thm_GlobalTheory_T_tempered_functional_seminorm_bound
import Theorems.hex_12.hex_66.Thm_GlobalTheory_T_weak_continuity_derivative_continuous
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.AdmInt
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
namespace GlobalTheory.AdmInt
theorem _root_.solution {S₁ S₂ : Type} [TopologicalSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁] [TopologicalSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂]
    [BorelSpace S₂] (μ₁ : Measure S₁) (μ₂ : Measure S₂) [IsFiniteMeasure μ₁] (f : S₁ → S₂ → SchwartzMap D ℂ)
    (hw : ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, Continuous fun p : S₁ × S₂ => T (f p.1 p.2))
    (hb : ∀ m n : ℕ, ∃ c : S₂ → ℝ, Continuous c ∧ Integrable c μ₂ ∧ ∀ s t, SchwartzMap.seminorm ℂ m n (f s t) ≤ c t) :
    ∃ F : SchwartzMap D ℂ, ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, (∀ s, Integrable (fun t => T (f s t)) μ₂) ∧
      Integrable (fun s => ∫ t, T (f s t) ∂μ₂) μ₁ ∧ T F = ∫ s, ∫ t, T (f s t) ∂μ₂ ∂μ₁ := by
  choose c hcc hci hcb using hb
  have hwt : ∀ s (T : SchwartzMap D ℂ →L[ℂ] ℂ), Continuous fun t => T (f s t) := fun s T =>
    (hw T).comp (continuous_const.prodMk continuous_id)
  have hG : ∀ s, ∃ G : SchwartzMap D ℂ,
      (∀ (n : ℕ) (x : D), iteratedFDeriv ℝ n G x = ∫ t, iteratedFDeriv ℝ n (f s t) x ∂μ₂) ∧
      ∀ m n, SchwartzMap.seminorm ℂ m n G ≤ ∫ t, c m n t ∂μ₂ := by
    intro s
    have hd := GlobalTheory.T.weak_continuity_derivative_continuous (f s) (hwt s)
    obtain ⟨G, -, hG1, hG2⟩ := GlobalTheory.T.schwartz_integral_of_integrable_bounds μ₂ (f s) (fun n x => (hd n x).aestronglyMeasurable)
      (fun m n => ⟨c m n, hci m n, hcb m n s⟩)
    exact ⟨G, hG1, fun m n => hG2 m n (c m n) (hci m n) (hcb m n s)⟩
  choose G hG1 hG2 using hG
  have hfc : ∀ s, Continuous (f s) := fun s =>
    GlobalTheory.T.schwartz_continuous_of_seminorm_bounds (f s) (GlobalTheory.T.weak_continuity_derivative_continuous (f s) (hwt s)) (fun m n => ⟨c m n, hcc m n, hcb m n s⟩)
  have hTG : ∀ s (T : SchwartzMap D ℂ →L[ℂ] ℂ), T (G s) = ∫ t, T (f s t) ∂μ₂ := fun s T =>
    GlobalTheory.T.schwartz_integral_eq_of_bounds μ₂ (f s) (G s) (hfc s) (fun m n => ⟨c m n, hci m n, hcb m n s⟩) (hG1 s) T
  have hTb : ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, ∃ b : S₂ → ℝ, Integrable b μ₂ ∧ ∀ s t, ‖T (f s t)‖ ≤ b t := by
    intro T
    obtain ⟨N, C, hC, hT⟩ := GlobalTheory.T.tempered_functional_seminorm_bound T
    refine ⟨fun t => C * ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), c m n t, ?_, fun s t => ?_⟩
    · exact (integrable_finset_sum _ fun m _ => integrable_finset_sum _ fun n _ => hci m n).const_mul C
    · refine (hT _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hcb m n s t
  have hint : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) s, Integrable (fun t => T (f s t)) μ₂ := fun T s => by
    obtain ⟨b, hbi, hbb⟩ := hTb T
    exact hbi.mono' (hwt s T).aestronglyMeasurable (ae_of_all _ fun t => hbb s t)
  have hGc : ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, Continuous fun s => T (G s) := by
    intro T
    obtain ⟨b, hbi, hbb⟩ := hTb T
    simp_rw [hTG _ T]
    exact continuous_of_dominated (fun s => (hwt s T).aestronglyMeasurable) (fun s => ae_of_all _ fun t => hbb s t) hbi
      (ae_of_all _ fun t => (hw T).comp (continuous_id.prodMk continuous_const))
  have hGb : ∀ m n : ℕ, ∃ c' : S₁ → ℝ, Integrable c' μ₁ ∧ ∀ s, SchwartzMap.seminorm ℂ m n (G s) ≤ c' s :=
    fun m n => ⟨fun _ => ∫ t, c m n t ∂μ₂, integrable_const _, fun s => hG2 s m n⟩
  have hGcont : Continuous G :=
    GlobalTheory.T.schwartz_continuous_of_seminorm_bounds G (GlobalTheory.T.weak_continuity_derivative_continuous G hGc) (fun m n => ⟨fun _ => ∫ t, c m n t ∂μ₂, continuous_const, fun s => hG2 s m n⟩)
  obtain ⟨F, -, hF1, -⟩ := GlobalTheory.T.schwartz_integral_of_integrable_bounds μ₁ G (fun n x => (GlobalTheory.T.weak_continuity_derivative_continuous G hGc n x).aestronglyMeasurable) hGb
  refine ⟨F, fun T => ⟨hint T, ?_, ?_⟩⟩
  · have e : (fun s => ∫ t, T (f s t) ∂μ₂) = fun s => T (G s) := funext fun s => (hTG s T).symm
    rw [e]
    obtain ⟨b, hbi, hbb⟩ := hTb T
    refine (integrable_const (∫ t, b t ∂μ₂)).mono' (hGc T).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [hTG s T]
    exact norm_integral_le_of_norm_le hbi (ae_of_all _ fun t => hbb s t)
  · rw [GlobalTheory.T.schwartz_integral_eq_of_bounds μ₁ G F hGcont hGb hF1 T]
    exact integral_congr_ae (ae_of_all _ fun s => hTG s T)
end GlobalTheory.AdmInt
