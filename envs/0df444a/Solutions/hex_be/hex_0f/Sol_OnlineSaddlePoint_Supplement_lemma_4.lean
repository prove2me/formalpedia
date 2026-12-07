-- Prove2me | solution 1 for OnlineSaddlePoint.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:02:39.884483+00:00
-- url     : https://prove2.me/submissions/d5bae054-a5a7-409b-81f9-7b8d10364eb1

import Mathlib
import Definitions.hex_1d.hex_c2.Def_OnlineSaddlePoint_Supplement_restrictedSimplex
import Definitions.hex_84.hex_fb.Def_OnlineSaddlePoint_Supplement_negEntropy

open OnlineSaddlePoint
open OnlineSaddlePoint.Supplement

/-- **Lemma 4 (Lipschitz constant of the negative entropy on `Δ_θ`).** Rivera Cardoso, Wang, Xu,
arXiv:1806.08301v3, Lemma 4, p.16: "The function `R(x) ≜ ∑_{i=1}^d x_i ln(x_i)` is `G_R`-Lipschitz
continuous with respect to `‖·‖₁` over `Δ_θ` with `G_R = max{|ln(θ)|, 1}`."

**Formalization Note.** `Δ_θ` is `restrictedSimplex d θ` in `PiLp 1 (fun _ : Fin d => ℝ)`, whose norm
is the `ℓ₁` norm. Lipschitz continuity over `Δ_θ` is
`|R(a) − R(b)| ≤ G_R ‖a − b‖₁` for `a, b ∈ Δ_θ`. `θ > 0` is required: `ln θ` is undefined at
`θ = 0` (and with Lean's `Real.log 0 = 0` the claim would be false there, since the entropy is not
Lipschitz on the whole simplex). No upper bound `θ ≤ 1/d` is needed: for `θ > 1/d` the set `Δ_θ`
is empty. -/
theorem solution {d : ℕ} (θ : ℝ) (hθ : 0 < θ) :
    ∀ a ∈ restrictedSimplex d θ, ∀ b ∈ restrictedSimplex d θ,
      |negEntropy a - negEntropy b| ≤ max |Real.log θ| 1 * ‖a - b‖ := by
        intro a ha b hb
        set G := max |Real.log θ| 1 with hG
        have hG1 : 1 ≤ G := le_max_right _ _
        have hG2 : -Real.log θ ≤ G := le_trans (neg_le_abs _) (le_max_left _ _)
        have h1 : ∀ x y : ℝ, θ ≤ x → x ≤ 1 → θ ≤ y → y ≤ x →
            |x * Real.log x - y * Real.log y| ≤ G * |x - y| := by
          intro x y hx hx1 hy hyx
          have hy0 : 0 < y := lt_of_lt_of_le hθ hy
          have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
          have hl1 : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
          have hl2 : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
          have hl3 : Real.log θ ≤ Real.log y := Real.log_le_log hθ hy
          have hl4 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
          rw [Real.log_div hx0.ne' hy0.ne'] at hl4
          have hl5 : y * (Real.log x - Real.log y) ≤ x - y := by
            have := mul_le_mul_of_nonneg_left hl4 hy0.le
            rw [mul_sub y (x / y), mul_div_cancel₀ _ hy0.ne'] at this
            linarith
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y), abs_le]
          have e1 : (x - y) * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hl2
          have e2 : 0 ≤ (G - 1) * (x - y) := mul_nonneg (by linarith) (by linarith)
          have e3 : 0 ≤ x * (Real.log x - Real.log y) := mul_nonneg hx0.le (by linarith)
          have e4 : 0 ≤ (x - y) * (Real.log y - Real.log θ) := mul_nonneg (by linarith) (by linarith)
          have e5 : 0 ≤ (x - y) * (G + Real.log θ) := mul_nonneg (by linarith) (by linarith)
          constructor <;> nlinarith
        have h2 : ∀ x y : ℝ, θ ≤ x → x ≤ 1 → θ ≤ y → y ≤ 1 →
            |x * Real.log x - y * Real.log y| ≤ G * |x - y| := by
          intro x y hx hx1 hy hy1
          rcases le_total y x with h | h
          · exact h1 x y hx hx1 hy h
          · rw [abs_sub_comm, abs_sub_comm x y]; exact h1 y x hy hy1 hx h
        have hle : ∀ z ∈ restrictedSimplex d θ, ∀ i, z i ≤ 1 := by
          intro z hz i
          have hn := hz.1
          rw [PiLp.norm_eq_of_L1] at hn
          have : ‖z i‖ ≤ ∑ j, ‖z j‖ :=
            Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
          rw [Real.norm_eq_abs] at this
          linarith [le_abs_self (z i)]
        rw [PiLp.norm_eq_of_L1]
        unfold negEntropy
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        exact h2 _ _ (ha.2 i) (hle a ha i) (hb.2 i) (hle b hb i)
