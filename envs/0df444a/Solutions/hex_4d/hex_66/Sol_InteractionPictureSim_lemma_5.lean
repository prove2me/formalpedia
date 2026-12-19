-- Prove2me | solution 1 for InteractionPictureSim.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-19T03:23:45.788772+00:00
-- url     : https://prove2.me/submissions/e6230236-c475-4683-b358-58c41fd2f775

import Theorems.hex_5e.hex_94.Thm_InteractionPictureSim_lemma_11
import Theorems.hex_c9.hex_7e.Thm_InteractionPictureSim_lemma_12
import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
import Definitions.hex_4f.hex_98.Def_InteractionPictureSim_RiemannSum

open scoped Matrix.Norms.L2Operator

open InteractionPictureSim

/-- **Lemma 5** (Error from truncating and discretizing the Dyson series; p. 6), corrected:
condition 1 is `max_s ‖H(s)‖ t ≤ 1/e` in place of the printed `ln 2` (false as printed).
Let `H : [0, t] → ℂ^{N×N}` be differentiable, `t > 0`, with `‖Ḣ‖` integrable on `[0, t]`,
`⟨‖Ḣ‖⟩ = (1/t) ∫_0^t ‖dH(s)/ds‖ ds`, and let `U` be the time-ordered exponential
`T e^{−i∫_0^s H}` on `[0, t]` (`U 0 = 1`, `U' = −iHU`). For every `ε ∈ (0, 2^{1−e}]`, if
1. `max_{s∈[0,t]} ‖H(s)‖ · t ≤ 1/e`,
2. `K = ⌈−1 + 2 ln(2/ε) / (ln ln(2/ε) + 1)⌉`,
3. `M ≥ max{(16t²/ε)(⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²), K²}`,
then `‖U(t) − Σ_{k=0}^K (−it/M)^k B_k‖ ≤ ε` in spectral norm, where
`B_k = Σ_{0 ≤ m_1 < ⋯ < m_k < M} H(m_k t/M) ⋯ H(m_1 t/M)`. -/
theorem solution {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hHdot : IntervalIntegrable (fun s => ‖derivWithin H (Set.Icc 0 t) s‖) MeasureTheory.volume 0 t)
    (U : ℝ → Mat N) (hU : IsPropagatorOn H t U)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ (2 : ℝ) ^ (1 - Real.exp 1))
    (hαt : maxNorm H t * t ≤ Real.exp (-1))
    (K : ℕ) (hK : (K : ℤ) = ⌈-1 + 2 * Real.log (2 / ε) / (Real.log (Real.log (2 / ε)) + 1)⌉)
    (M : ℕ) (hM₁ : 16 * t ^ 2 / ε * (avgRate H t + maxNorm H t ^ 2) ≤ M)
    (hM₂ : (K : ℝ) ^ 2 ≤ M) :
    ‖U t - ∑ k ∈ Finset.range (K + 1), (-Complex.I * (t : ℂ) / (M : ℂ)) ^ k • riemannDyson H t M k‖
      ≤ ε := by
  have hhalf : 0 < ε/2 := by positivity
  have hpow : (2 : ℝ)^(1-Real.exp 1)=2*(2 : ℝ)^(-Real.exp 1) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  have hsmall : ε/2 ≤ (2 : ℝ)^(-Real.exp 1) := by
    rw [hpow] at hε'
    linarith
  have hone : (1 : ℝ)/(ε/2)=2/ε := by field_simp
  have hk11 : ⌈-1+2*Real.log (1/(ε/2))/(Real.log (Real.log (1/(ε/2)))+1)⌉ ≤ (K : ℤ) := by
    simp only [hone]
    exact le_of_eq hK.symm
  have htrunc := InteractionPictureSim.lemma_11 H t ht.le hH U hU (ε/2) hhalf hsmall hαt K hk11
  have hinv : Real.exp (-1) ≤ 1/(2 : ℝ) := by
    calc
      Real.exp (-1) = 1/Real.exp 1 := by rw [Real.exp_neg, one_div]
      _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  have hlog : 1/(2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : Real.exp (maxNorm H t*t) ≤ 2 := by
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (hαt.trans (hinv.trans hlog))
      _ = 2 := Real.exp_log (by norm_num)
  have hRate : 0 ≤ avgRate H t := by
    unfold avgRate
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall ht.le (fun _ => norm_nonneg _))
  have hmesh : t^2/(ε/2)*4*Real.exp (maxNorm H t*t)*(avgRate H t+maxNorm H t^2) ≤ (M : ℝ) := by
    calc
      _ = t^2*(1/(ε/2))*4*Real.exp (maxNorm H t*t)*(avgRate H t+maxNorm H t^2) := by ring
      _ = t^2*(2/ε)*4*Real.exp (maxNorm H t*t)*(avgRate H t+maxNorm H t^2) := by rw [hone]
      _ = (8*t^2/ε*(avgRate H t+maxNorm H t^2))*Real.exp (maxNorm H t*t) := by ring
      _ ≤ (8*t^2/ε*(avgRate H t+maxNorm H t^2))*2 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 16*t^2/ε*(avgRate H t+maxNorm H t^2) := by ring
      _ ≤ M := hM₁
  have hdisc := InteractionPictureSim.lemma_12 H t ht hH hHdot K (ε/2) hhalf M hmesh hM₂
  let P := ∑ k ∈ Finset.range (K+1), (-Complex.I)^k • dysonTerm H k t
  let Q := ∑ k ∈ Finset.range (K+1), (-Complex.I*(t : ℂ)/(M : ℂ))^k • riemannDyson H t M k
  change ‖U t-Q‖ ≤ ε
  calc
    _ = ‖(U t-P)+(P-Q)‖ := by congr 1; abel
    _ ≤ ‖U t-P‖+‖P-Q‖ := norm_add_le _ _
    _ ≤ ε/2+ε/2 := add_le_add htrunc hdisc
    _ = ε := by ring

