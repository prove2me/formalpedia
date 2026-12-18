-- Prove2me | solution 1 for CalibMechDesign.activeCouplingPayoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:35.53248+00:00
-- url     : https://prove2.me/submissions/5b6298d7-3239-4512-8c38-ccc3bc561315

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign Finset

theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (v : A → Θ → ℝ) (r : Θ → A → ℝ) (a0 : A) (hdev : LacksPUD f v r)
    (hir : ExAnteIR f v a0 r) (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (B : Θ → Θ → ℝ) (hB : ∀ t j, 0 ≤ B t j)
    (hrow : ∀ t, ∑ j, B t j = c * f t) (hcol : ∀ j, ∑ t, B t j = c * f j) :
    (∑ t, ∑ j, B t j * ∑ a, r j a * v a t) + (1-c) * (∑ t, f t * v a0 t) ≤
      ∑ t, f t * ∑ a, r t a * v a t := by
  classical
  have hzero (t j) (h : c * f t = 0) : B t j = 0 :=
    le_antisymm ((single_le_sum (fun j _ => hB t j) (mem_univ j)).trans ((hrow t).trans h).le) (hB t j)
  let σ t j := if c * f t = 0 then f j else B t j / (c * f t)
  have hs t : σ t ∈ stdSimplex ℝ Θ := by
    by_cases h : c * f t = 0
    · simpa only [σ,if_pos h] using hf
    · refine ⟨fun j => by simp only [σ,if_neg h]; exact div_nonneg (hB t j) (mul_nonneg hc.1 (hf.1 t)),?_⟩
      simp only [σ,if_neg h,← sum_div,hrow,div_self h]
  have hmass (t j) : c * f t * σ t j = B t j := by
    by_cases h : c * f t = 0
    · rw [h,hzero t j h,zero_mul]
    · simp only [σ,if_neg h]; rw [mul_comm,div_mul_cancel₀ _ h]
  let U := ∑ t, f t * ∑ a, r t a * v a t
  have hlim : (∑ t, ∑ j, B t j * ∑ a, r j a * v a t) ≤ c * U := by
    by_cases h : c = 0
    · simp [hzero,h]
    · have hσ : IsUndetectable f σ := by
        refine ⟨hs,fun j => mul_left_cancel₀ h ?_⟩
        rw [mul_sum,← hcol]
        apply sum_congr rfl; intro t _; rw [← mul_assoc,hmass]
      have hdup := mul_le_mul_of_nonneg_left (hdev σ hσ) hc.1
      calc
        _ = c * ∑ t, f t * ∑ j, σ t j * ∑ a, r j a * v a t := by
          simp only [mul_sum,← hmass,mul_assoc]
        _ ≤ _ := hdup
  change _ ≤ U
  have hp : (∑ t, f t * v a0 t) ≤ U := hir
  nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hc.2)]
