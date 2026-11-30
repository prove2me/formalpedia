-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.quotient_by_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:02:38.518287+00:00
-- url     : https://prove2.me/submissions/4f5657bd-0af3-47fc-bb6f-de045daffa54

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
import Theorems.hex_ef.hex_d7.Thm_GlobalTheory_ThetaTranslateLocal_iso_congr
import Theorems.hex_71.hex_5d.Thm_GlobalTheory_ThetaTranslateLocal_iso_mul
import Theorems.hex_ba.hex_c5.Thm_GlobalTheory_ThetaTranslateLocal_thetaExp_neg
import Theorems.hex_cb.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_theta_factor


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ), IsFactor B τ (stdLat g) j → InducesPolarisation B τ (stdLat g) j → ∀ ι : Pt E g → ℂ, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι → IsFactor B τ (stdLat g) (fun l P => j l P / Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2)) ∧ (∀ b ∈ B, ∃ f : Fl g → (Fin g → ℂ) → ℂ, (∀ l ∈ stdLat g, Differentiable ℂ (f l) ∧ ∀ z, j l (b, z) / Complex.exp (2 * π * Complex.I * thetaExp (τ b) l z) = Complex.exp (2 * π * Complex.I * f l z)) ∧ ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ z, f l (z + per (τ b) l') + f l' z - f l' (z + per (τ b) l) - f l z = 0) ∧ IsBundleIso B τ (stdLat g) (mulPullFactor (-1) (fun l P => j l P / Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2))) (fun l P => j l P / Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2)) ι := by
  intro g E _ _ B τ hτ j hj hpol ι hι
  obtain ⟨hθf, hθp⟩ := theta_factor hτ
  refine ⟨⟨fun l hl => ⟨by simp only [div_eq_mul_inv]; exact (hj.1 l hl).1.mul ((hθf.1 l hl).1.inv (hθf.1 l hl).2),
    fun P hP => div_ne_zero ((hj.1 l hl).2 P hP) ((hθf.1 l hl).2 P hP)⟩,
    fun l hl l' hl' P hP => ?_⟩, fun b hb => ?_, ?_⟩
  · have e1 := hj.2 l hl l' hl' P hP
    have e2 := hθf.2 l hl l' hl' P hP
    simp only at e2 ⊢
    rw [e1, e2, mul_div_mul_comm]
  · obtain ⟨f, hf, hrel⟩ := hpol b hb
    obtain ⟨fθ, hfθ, hrelθ⟩ := hθp b hb
    refine ⟨fun l z => f l z - fθ l z, fun l hl => ⟨(hf l hl).1.sub (hfθ l hl).1, fun z => ?_⟩,
      fun l hl l' hl' z => ?_⟩
    · have e := (hfθ l hl).2 z
      simp only at e
      rw [(hf l hl).2 z, e, ← Complex.exp_sub]
      ring_nf
    · linear_combination hrel l hl l' hl' z - hrelθ l hl l' hl' z
  · have h := iso_mul (fun l P => (Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2))⁻¹) hι
    refine iso_congr (fun l _ P _ => ?_) (fun l _ P _ => ?_) h
    · simp only [mulPullFactor]
      rw [show (mulN (-1) P).1 = P.1 from rfl, show (mulN (-1) P).2 = (-1 : ℤ) • P.2 from rfl,
        thetaExp_neg, div_eq_mul_inv, mul_comm]
    · simp only [div_eq_mul_inv, mul_comm]
end GlobalTheory.ThetaTranslateLocal
