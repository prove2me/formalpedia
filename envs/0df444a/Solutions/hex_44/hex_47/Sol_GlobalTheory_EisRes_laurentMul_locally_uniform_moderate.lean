-- Prove2me | solution 1 for GlobalTheory.EisRes.laurentMul_locally_uniform_moderate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:34.92095+00:00
-- url     : https://prove2.me/submissions/422022ae-e873-423a-8714-f90be3f0313e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_22.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyUniformModerateGrowth
import Definitions.hex_5e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDerivativeBoundSetting
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_da.hex_09.Thm_GlobalTheory_WeakHolFamily_locally_uniform_moderate_growth
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.EisRes
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ) (Eis : ℂ → GAd σ J → ℂ) (c : ℂ → ℂ),
    HidaSetting σ J X Y L a h → EisensteinHyp σ J (col0 X) (col0 Y) h Eis c →
    ∀ (k : ℕ) (U : Set ℂ) (H : ℂ → GAd σ J → ℂ), U ∈ 𝓝 (((n : ℂ) - 1) / 2) → (∀ g, DifferentiableOn ℂ (H · g) U) →
      (∀ s ∈ U, s ≠ (((n : ℂ) - 1) / 2) → ∀ g, H s g = (s - (((n : ℂ) - 1) / 2)) ^ k * Eis s g) →
      ∃ V ∈ 𝓝 (((n : ℂ) - 1) / 2), ∃ (C : ℝ) (N : ℕ), ∀ s ∈ V, ∀ g, ‖H s g‖ ≤ C * (height σ J g : ℝ) ^ N := by
  intro F E _ _ _ _ _ σ n J r X Y L a h Eis c _hS hP k U H hU hH hHE
  obtain ⟨k₀, U₀, H₀, hU₀, hH₀E, hH₀sm, hH₀w⟩ := hP.2.2.2.1 (((n : ℂ) - 1) / 2)
  obtain ⟨V₀, hV₀, C₀, N₀, hB⟩ := GlobalTheory.WeakHolFamily.locally_uniform_moderate_growth F E σ n J H₀ _ U₀ hU₀ hH₀sm hH₀w
  have hW : U ∩ U₀ ∩ V₀ ∈ 𝓝 (((n : ℂ) - 1) / 2) := inter_mem (inter_mem hU hU₀) hV₀
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 hW
  set ρ : ℂ := ((n : ℂ) - 1) / 2 with hρ
  have hr : (0:ℝ) < R / 2 := half_pos hR
  have hcb : Metric.closedBall ρ (R / 2) ⊆ U ∩ U₀ ∩ V₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRsub
  refine ⟨Metric.ball ρ (R / 2), Metric.ball_mem_nhds ρ hr, (R / 2) ^ k / (R / 2) ^ k₀ * C₀, N₀, ?_⟩
  intro s hs g
  have hd : DiffContOnCl ℂ (H · g) (Metric.ball ρ (R / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball ρ hr.ne']
    exact (hH g).mono (fun z hz => (hcb hz).1.1)
  have hfr : ∀ z ∈ frontier (Metric.ball ρ (R / 2)),
      ‖H z g‖ ≤ (R / 2) ^ k / (R / 2) ^ k₀ * C₀ * (height σ J g : ℝ) ^ N₀ := by
    intro z hz
    rw [frontier_ball ρ hr.ne'] at hz
    have hz' : dist z ρ = R / 2 := hz
    have hzc : z ∈ Metric.closedBall ρ (R / 2) := Metric.sphere_subset_closedBall hz
    obtain ⟨⟨hzU, hzU₀⟩, hzV₀⟩ := hcb hzc
    have hne : z ≠ ρ := by
      intro e
      rw [e, dist_self] at hz'
      linarith
    have h1 := hHE z hzU hne g
    have h2 := hH₀E z hzU₀ hne g
    have hn : ‖z - ρ‖ = R / 2 := by rw [← dist_eq_norm]; exact hz'
    have hb := hB z hzV₀ g
    rw [h2, norm_mul, norm_pow, hn] at hb
    rw [h1, norm_mul, norm_pow, hn]
    have hpos : 0 < (R / 2) ^ k₀ := pow_pos hr _
    have hq : 0 ≤ (R / 2) ^ k / (R / 2) ^ k₀ := div_nonneg (pow_pos hr _).le hpos.le
    calc (R / 2) ^ k * ‖Eis z g‖ = (R / 2) ^ k / (R / 2) ^ k₀ * ((R / 2) ^ k₀ * ‖Eis z g‖) := by
          field_simp
      _ ≤ (R / 2) ^ k / (R / 2) ^ k₀ * (C₀ * (height σ J g : ℝ) ^ N₀) := mul_le_mul_of_nonneg_left hb hq
      _ = (R / 2) ^ k / (R / 2) ^ k₀ * C₀ * (height σ J g : ℝ) ^ N₀ := by ring
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hfr (subset_closure hs)
end GlobalTheory.EisRes
