-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.exists_local_theta_translate_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:26:58.975743+00:00
-- url     : https://prove2.me/submissions/0a8eab31-9e3f-4681-8801-7f2a06c80203

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
import Theorems.hex_3e.hex_ff.Thm_GlobalTheory_ThetaTranslateLocal_mem_cov
import Theorems.hex_83.hex_b2.Thm_GlobalTheory_ThetaTranslateLocal_transl_mem_cov
import Theorems.hex_a0.hex_43.Thm_GlobalTheory_ThetaTranslateLocal_iso_comp
import Theorems.hex_c6.hex_f3.Thm_GlobalTheory_ThetaTranslateLocal_iso_inv
import Theorems.hex_eb.hex_b8.Thm_GlobalTheory_ThetaTranslateLocal_iso_mono
import Theorems.hex_ef.hex_d7.Thm_GlobalTheory_ThetaTranslateLocal_iso_congr
import Theorems.hex_71.hex_5d.Thm_GlobalTheory_ThetaTranslateLocal_iso_mul
import Theorems.hex_f7.hex_42.Thm_GlobalTheory_ThetaTranslateLocal_iso_negPull
import Theorems.hex_f0.hex_64.Thm_GlobalTheory_ThetaTranslateLocal_theta_translate_iso_char
import Theorems.hex_56.hex_3a.Thm_GlobalTheory_ThetaTranslateLocal_quotient_by_theta
import Theorems.hex_df.hex_49.Thm_GlobalTheory_ThetaTranslateLocal_add_zero_of_add
import Theorems.hex_ff.hex_50.Thm_GlobalTheory_T_additive_period_exponent_linear
import Theorems.hex_8a.hex_90.Thm_GlobalTheory_T_factor_of_automorphy_logarithm
import Theorems.hex_93.hex_78.Thm_GlobalTheory_T_theta_quasi_periodic_normal_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.ThetaTranslateLocal
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → InducesPolarisation B τ (stdLat g) j → ∀ b₀ ∈ B, ∃ U : Set E, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ B ∧ ∃ (x : Fl g) (φ : Pt E g → ℂ), IsBundleIso U τ (stdLat g) (translPullFactor τ x (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2))) j φ := by
  intro g E _ _ _ B τ hτ j hj ⟨ι, hι⟩ hpol b₀ hb₀
  obtain ⟨hu, hdeg, hιu⟩ := quotient_by_theta hτ j hj hpol ι hι
  obtain ⟨U, hUo, hb₀U, hUB, hUc, s, hsc, hsadd, φ₁, hφ₁⟩ := GlobalTheory.T.factor_of_automorphy_logarithm hτ _ hu hdeg b₀ hb₀
  have hτU : IsPeriodMap U τ :=
    ⟨hUo, fun i k => (hτ.2.1 i k).mono hUB, fun b hb => hτ.2.2 b (hUB hb)⟩
  have hneg := add_zero_of_add hsadd

  have h1 := iso_congr (j₂ := fun l P => Complex.exp (2 * π * Complex.I * (-s l P.1)))
    (fun l hl P hP => by
      simp only [mulPullFactor, mulN]
      rw [hneg l hl P.1 (mem_cov.1 hP)]) (fun _ _ _ _ => rfl) (iso_negPull hφ₁)
  have hψ := iso_comp h1 (iso_comp (iso_mono hUB hιu) (iso_inv hφ₁))
  set ψ := fun P => φ₁ (mulN (-1) P) * (ι P * (φ₁ P)⁻¹) with hψdef
  have hq : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, ψ (transl τ l P) =
      Complex.exp (4 * π * Complex.I * s l P.1) * ψ P := by
    intro l hl P hP
    have e := hψ.2.2 l hl P hP
    have e2 : Complex.exp (4 * π * Complex.I * s l P.1) =
        Complex.exp (2 * π * Complex.I * s l P.1) * Complex.exp (2 * π * Complex.I * s l P.1) := by
      rw [← Complex.exp_add]; ring_nf
    have e3 : Complex.exp (2 * π * Complex.I * -s l P.1) * Complex.exp (2 * π * Complex.I * s l P.1) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc ψ (transl τ l P) = ψ (transl τ l P) * (Complex.exp (2 * π * Complex.I * -s l P.1) * Complex.exp (2 * π * Complex.I * s l P.1)) := by rw [e3, mul_one]
      _ = _ := by rw [e2, ← mul_assoc, e]; ring
  obtain ⟨a, ha, hψa⟩ := GlobalTheory.T.theta_quasi_periodic_normal_form hτU (fun l b => Complex.exp (4 * π * Complex.I * s l b)) ψ hψ.1 hψ.2.1 hq
  have hexp : ∀ l ∈ stdLat g, ∀ b ∈ U, Complex.exp (a b ⬝ᵥ per (τ b) l) = Complex.exp (4 * π * Complex.I * s l b) := by
    intro l hl b hb
    have hP : ((b, 0) : Pt E g) ∈ cov U g := mem_cov.2 hb
    have e1 := hq l hl _ hP
    have e2 := hψa _ (transl_mem_cov (τ := τ) (x := l) hP)
    have hne := hψ.2.1 _ hP
    simp only [transl, zero_add] at e1 e2
    rw [e2] at e1
    exact mul_left_cancel₀ hne (by linear_combination e1)
  obtain ⟨x, hx⟩ := GlobalTheory.T.additive_period_exponent_linear hτU hUc s a hsc hsadd ha hexp
  refine ⟨U, hUo, hb₀U, hUB, x, _, iso_comp (theta_translate_iso_char hτU x) (iso_comp (iso_mul _ hx) (iso_congr (fun _ _ _ _ => rfl) ?_ (iso_mul (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2)) hφ₁)))⟩
  intro l hl P hP
  field_simp [Complex.exp_ne_zero]
end GlobalTheory.ThetaTranslateLocal
