-- Prove2me | solution 1 for PositivityTheory.Xgp.t_gram_grad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:24:59.590238+00:00
-- url     : https://prove2.me/submissions/185c2b2e-ed66-4cae-88a3-6c96df18e5db

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
import Definitions.hex_04.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramGrad
import Theorems.hex_51.hex_ed.Thm_PositivityTheory_Xgp_gram_grad_inv_entry
import Theorems.hex_3d.hex_05.Thm_PositivityTheory_Xgp_gram_grad_mul_entry
import Theorems.hex_2f.hex_7d.Thm_PositivityTheory_Xgp_gram_grad_triple_entry
import Theorems.hex_b7.hex_19.Thm_PositivityTheory_Xgp_gram_grad_line_deriv
import Theorems.hex_6a.hex_9a.Thm_PositivityTheory_Xgp_gram_grad_triple_deriv
import Theorems.hex_fe.hex_d5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_hasDerivAt_log_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → Matrix (Fin n) (Fin n) ℂ) (V : E → Matrix (Fin n) (Fin k) ℂ) (x : E) (a M : ℝ), 0 < a → 0 ≤ M → (∀ p q, DifferentiableAt ℝ (fun y => G y p q) x) → (∀ p q, DifferentiableAt ℝ (fun y => V y p q) x) → (∀ᶠ y in nhds x, (G y).PosDef ∧ LinearIndependent ℂ (V y)ᵀ) → ((V x)ᴴ * G x * V x - (a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef → (∀ p q, ‖G x p q‖ ≤ M ∧ ‖fderiv ℝ (fun y => G y p q) x‖ ≤ M) → (∀ p q, ‖V x p q‖ ≤ M ∧ ‖fderiv ℝ (fun y => V y p q) x‖ ≤ M) → ‖fderiv ℝ (fun y => Real.log ((V y)ᴴ * G y * V y).det.re) x‖ ≤ 3 * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 * M ^ 3 / a := by
  intro n k E _ _ G V x a M ha hM hG hV hev hpsd bG bV
  by_cases hd : DifferentiableAt ℝ (fun y => Real.log ((V y)ᴴ * G y * V y).det.re) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨hGx, hVx⟩ := hev.self_of_nhds
  have hpos : ((V x)ᴴ * G x * V x).PosDef :=
    hGx.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff.mpr hVx)
  let G' : Matrix (Fin n) (Fin n) ℂ := fun p q => fderiv ℝ (fun y => G y p q) x v
  let V' : Matrix (Fin n) (Fin k) ℂ := fun p q => fderiv ℝ (fun y => V y p q) x v
  have h1 := PositivityTheory.Xgp.gram_grad.triple_deriv (fun s : ℝ => G (x + s • v)) (fun s : ℝ => V (x + s • v)) G' V' 0
    (fun p q => PositivityTheory.Xgp.gram_grad.line_deriv _ x (hG p q) v)
    (fun p q => PositivityTheory.Xgp.gram_grad.line_deriv _ x (hV p q) v)
  have h2 := ReciprocityTheory.GeometryOfNumbersTheory.hasDerivAt_log_det
    (fun s : ℝ => (V (x + s • v))ᴴ * G (x + s • v) * V (x + s • v)) _ 0 h1 (by simpa using hpos)
  have h3 := (PositivityTheory.Xgp.gram_grad.line_deriv _ x hd v).unique h2
  simp only [zero_smul, add_zero] at h3
  rw [h3]
  have hv := norm_nonneg v
  have bG' : ∀ p q, ‖G' p q‖ ≤ M * ‖v‖ := fun p q =>
    ((fderiv ℝ (fun y => G y p q) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (bG p q).2 hv)
  have bV' : ∀ p q, ‖V' p q‖ ≤ M * ‖v‖ := fun p q =>
    ((fderiv ℝ (fun y => V y p q) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (bV p q).2 hv)
  have b3 : ∀ p q, ‖(V'ᴴ * G x * V x + (V x)ᴴ * G' * V x + (V x)ᴴ * G x * V') p q‖ ≤
      3 * (n : ℝ) ^ 2 * M ^ 3 * ‖v‖ := by
    intro p q
    have t1 := PositivityTheory.Xgp.gram_grad.triple_entry V' (V x) (G x) _ _ _ (by positivity) hM bV'
      (fun p q => (bG p q).1) (fun p q => (bV p q).1) p q
    have t2 := PositivityTheory.Xgp.gram_grad.triple_entry (V x) (V x) G' _ _ _ hM (by positivity)
      (fun p q => (bV p q).1) bG' (fun p q => (bV p q).1) p q
    have t3 := PositivityTheory.Xgp.gram_grad.triple_entry (V x) V' (G x) _ _ _ hM hM
      (fun p q => (bV p q).1) (fun p q => (bG p q).1) bV' p q
    rw [Matrix.add_apply, Matrix.add_apply]
    refine norm_add₃_le.trans ?_
    nlinarith
  have b4 := PositivityTheory.Xgp.gram_grad.mul_entry _ _ _ _ (by positivity)
    (PositivityTheory.Xgp.gram_grad.inv_entry _ a ha hpos hpsd) b3
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => b4 i i).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
end PositivityTheory.Xgp
