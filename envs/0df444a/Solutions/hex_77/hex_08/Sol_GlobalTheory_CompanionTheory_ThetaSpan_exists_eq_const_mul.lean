-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.exists_eq_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:53.823058+00:00
-- url     : https://prove2.me/submissions/3f9f977b-fb6f-43c1-8492-a42b1077aafd

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ}
variable {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution {f e : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (he : Differentiable ℂ e) (C : ℝ) (hC : 0 < C) (hn : ∀ w, ‖f w‖ = C * ‖e w‖) (h0 : e ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ f = c • e := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, e w ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (funext h)
  have hnear : ∀ᶠ w in 𝓝 w₀, e w ≠ 0 := he.continuous.continuousAt.eventually_ne hw₀
  have hd : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ (fun w => f w / e w) w :=
    hnear.mono fun w hw => by
      simp only [div_eq_mul_inv]
      exact hf.differentiableAt.mul (he.differentiableAt.inv hw)
  have hmax : IsLocalMax (norm ∘ fun w => f w / e w) w₀ := by
    have hc : ∀ w, e w ≠ 0 → ‖f w / e w‖ = C := fun w hw => by
      rw [norm_div, hn, mul_div_assoc, div_self (norm_ne_zero_iff.2 hw), mul_one]
    filter_upwards [hnear] with w hw
    simp only [Function.comp, hc w hw, hc w₀ hw₀, le_refl]
  have hev := Complex.eventually_eq_of_isLocalMax_norm hd hmax
  set c := f w₀ / e w₀ with hcdef
  have hne : ∀ᶠ w in 𝓝 w₀, f w = c * e w := by
    filter_upwards [hev, hnear] with w h1 h2
    rw [← h1]
    field_simp
  have hc0 : c ≠ 0 := by
    intro h
    have := hn w₀
    have h1 : f w₀ = 0 := by
      have := hne.self_of_nhds
      rw [this, h, zero_mul]
    rw [h1, norm_zero] at this
    exact (mul_pos hC (norm_pos_iff.2 hw₀)).ne this
  refine ⟨c, hc0, funext fun w => ?_⟩

  let φ : ℂ → ℂ := fun t => f (w₀ + t • (w - w₀)) - c * e (w₀ + t • (w - w₀))
  have hl : Differentiable ℂ fun t : ℂ => w₀ + t • (w - w₀) := by fun_prop
  have hφ : Differentiable ℂ φ := (hf.comp hl).sub ((he.comp hl).const_mul c)
  have ha : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hz : φ =ᶠ[𝓝 0] 0 := by
    have hc : Tendsto (fun t : ℂ => w₀ + t • (w - w₀)) (𝓝 0) (𝓝 w₀) := by
      have := hl.continuous.tendsto 0
      simpa using this
    filter_upwards [hc.eventually hne] with t ht
    simp [φ, ht]
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (0 : ℂ)) hz (Set.mem_univ (1 : ℂ))
  simp only [φ, one_smul, add_sub_cancel, Pi.zero_apply] at this
  simpa using sub_eq_zero.1 this
end GlobalTheory.CompanionTheory.ThetaSpan
