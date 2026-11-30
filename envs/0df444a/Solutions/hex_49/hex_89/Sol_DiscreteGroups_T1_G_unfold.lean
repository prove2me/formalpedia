-- Prove2me | solution 1 for DiscreteGroups.T1.G.unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:20.165078+00:00
-- url     : https://prove2.me/submissions/2bd6b946-ad86-4d34-addd-e4d6a843d365

import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA
import Definitions.hex_fe.hex_28.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TsumEnormEq
import Theorems.hex_a0.hex_0d.Thm_DiscreteGroups_T1_G_lint_unfold
import Theorems.hex_cc.hex_57.Thm_DiscreteGroups_T1_G_aesm_of_inv
import Theorems.hex_43.hex_90.Thm_DiscreteGroups_T1_G_tst_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
set_option linter.unusedSimpArgs false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)
namespace DiscreteGroups.T1.G
theorem _root_.solution (hb : KerBasic) (hl2 : KernelL2RowsColumns) {φ : X.G → ℂ} (hφ : Tst φ) {f : X.G → ℂ}
    (hinv : ∀ γ : X.Γ, ∀ y, f ((γ : X.G) * y) = f y) (hf : MemLp f 2 X.ν) (x : X.G) :
    Integrable (fun y => φ (x⁻¹ * y) * f y) X.μ ∧
    ∫ y, ker X.Γ φ x y * f y ∂X.ν = ∫ y, φ (x⁻¹ * y) * f y ∂X.μ := by
  have hfm : AEStronglyMeasurable f X.μ := aesm_of_inv X hinv hf.1
  have hk := (hl2 X _ (tst_norm X hφ)).2 x
  have hint : Integrable (fun y => ker X.Γ (fun w => ((‖φ w‖ : ℝ) : ℂ)) x y * f y) X.ν := hk.integrable_mul hf
  have hlu := lint_unfold X hb hφ hinv hf.1 x
  have hgm : AEStronglyMeasurable (fun y => φ (x⁻¹ * y) * f y) X.μ :=
    (hφ.1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hfm
  have hlin : ∫⁻ y, ‖φ (x⁻¹ * y) * f y‖ₑ ∂X.μ =
      ∑' γ : X.Γ, ∫⁻ y, ‖φ (x⁻¹ * (γ : X.G) * y) * f y‖ₑ ∂X.ν := by
    rw [X.fd.lintegral_eq_tsum'']
    refine tsum_congr fun γ => ?_
    refine lintegral_congr fun y => ?_
    simp only [Subgroup.smul_def, smul_eq_mul]
    rw [hinv γ y, mul_assoc]
  have hgi : Integrable (fun y => φ (x⁻¹ * y) * f y) X.μ :=
    ⟨hgm, by rw [HasFiniteIntegral, hlin, hlu]; exact hint.2⟩
  refine ⟨hgi, ?_⟩
  rw [X.fd.integral_eq_tsum'' _ hgi]
  have h1 : ∀ γ : X.Γ, ∫ y in X.F, φ (x⁻¹ * ((γ : X.Γ) • y)) * f ((γ : X.Γ) • y) ∂X.μ =
      ∫ y, φ (x⁻¹ * (γ : X.G) * y) * f y ∂X.ν := fun γ => by
    show _ = ∫ y in X.F, _ ∂X.μ
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Subgroup.smul_def, smul_eq_mul]
    rw [hinv γ y, mul_assoc]
  simp_rw [h1]
  rw [← integral_tsum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [tsum_mul_right, tsum_eq_finsum ((hb X φ hφ).1 x y)]
    rfl
  · intro γ
    exact (hφ.1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hf.1
  · rw [lint_unfold X hb hφ hinv hf.1 x]
    exact hint.2.ne
end DiscreteGroups.T1.G
