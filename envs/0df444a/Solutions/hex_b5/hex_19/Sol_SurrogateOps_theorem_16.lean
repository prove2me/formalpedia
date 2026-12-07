-- Prove2me | solution 1 for SurrogateOps.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:08:27.571392+00:00
-- url     : https://prove2.me/submissions/d9bba184-9ddc-498f-aedb-e33859657015

import Mathlib
import Definitions.hex_54.hex_6d.Def_SurrogateOps_GradAccAt

open SurrogateOps

/-- **Theorem 16 (Gradient accuracy at `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through Operations on
Sub-models, arXiv:2112.08411v1, Theorem 16, eq. (2), p.10.
For `F = f₁⋯f_n`, `F̃_Δ = f̃_{1,Δ}⋯f̃_{n,Δ}`, models exact at `x0` and `N_F = min{N_i}`:
`‖∇F(x0) - ∇F̃_Δ(x0)‖ ≤ K Δ^{N_F}` with `K` the constant (2), and `{F̃_Δ}` provides order-`N_F`
gradient accuracy of `F` at `x0`.

**Formalization Note.** `Fin n` replaces `{1, …, n}`; `IsLeast (Set.range N) NF` says `NF` is the
minimum of the `N i` and forces `n ≥ 1`, the page's implicit range of `n`. Order-∞ function accuracy
at `x0` with constant `0` is the equality `fm i Δ x0 = f i x0` (p.6). `∇f̃_{i,Δ}(x0)` must exist for
the page's statement to make sense; `hm` states that. -/
theorem solution {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fm : Fin n → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar NF K : ℝ) (N κ : Fin n → ℝ)
    (hΔbar : 0 < Δbar) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hm : ∀ i, ∀ Δ ∈ Set.Ioc 0 Δbar, DifferentiableAt ℝ (fm i Δ) x0)
    (he : ∀ i, ∀ Δ ∈ Set.Ioc 0 Δbar, fm i Δ x0 = f i x0)
    (hg : ∀ i, GradAccAt (f i) (fm i) x0 Δbar (N i) (κ i))
    (hNF : IsLeast (Set.range N) NF)
    (hK : K = ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, |f j x0|) * κ i * Δbar ^ (N i - NF)) :
    (∀ Δ ∈ Set.Ioc 0 Δbar,
      ‖fderiv ℝ (fun x => ∏ i, f i x) x0 - fderiv ℝ (fun x => ∏ i, fm i Δ x) x0‖
        ≤ K * Δ ^ NF) ∧
    ∃ κ', GradAccAt (fun x => ∏ i, f i x) (fun Δ x => ∏ i, fm i Δ x) x0 Δbar NF κ' := by
      have main : ∀ Δ ∈ Set.Ioc 0 Δbar,
          ‖fderiv ℝ (fun x => ∏ i, f i x) x0 - fderiv ℝ (fun x => ∏ i, fm i Δ x) x0‖
            ≤ K * Δ ^ NF := by
        intro Δ hΔ
        have h1 : fderiv ℝ (fun x => ∏ i, f i x) x0
            = ∑ i, (∏ j ∈ Finset.univ.erase i, f j x0) • fderiv ℝ (f i) x0 :=
          fderiv_finsetProd (fun i _ => ((hf i).differentiable one_ne_zero) x0)
        have h2 : fderiv ℝ (fun x => ∏ i, fm i Δ x) x0
            = ∑ i, (∏ j ∈ Finset.univ.erase i, fm j Δ x0) • fderiv ℝ (fm i Δ) x0 :=
          fderiv_finsetProd (fun i _ => hm i Δ hΔ)
        have h3 : ∀ i, (∏ j ∈ Finset.univ.erase i, fm j Δ x0) = ∏ j ∈ Finset.univ.erase i, f j x0 :=
          fun i => Finset.prod_congr rfl (fun j _ => he j Δ hΔ)
        rw [h1, h2]
        simp_rw [h3]
        rw [← Finset.sum_sub_distrib]
        simp_rw [← smul_sub]
        rw [hK, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, |f j x0| := Finset.prod_nonneg fun j _ => abs_nonneg _
        obtain ⟨hN, hκ, hb⟩ := hg i
        have hb' := hb Δ hΔ
        have hNi : NF ≤ N i := hNF.2 ⟨i, rfl⟩
        have hpow : Δ ^ N i ≤ Δbar ^ (N i - NF) * Δ ^ NF := by
          have : Δ ^ N i = Δ ^ (N i - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ.1]; ring_nf
          rw [this]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith))
            (Real.rpow_nonneg hΔ.1.le _)
        calc (∏ j ∈ Finset.univ.erase i, |f j x0|) * ‖fderiv ℝ (f i) x0 - fderiv ℝ (fm i Δ) x0‖
            ≤ (∏ j ∈ Finset.univ.erase i, |f j x0|) * (κ i * Δ ^ N i) :=
              mul_le_mul_of_nonneg_left hb' hP
          _ ≤ (∏ j ∈ Finset.univ.erase i, |f j x0|) * (κ i * (Δbar ^ (N i - NF) * Δ ^ NF)) := by
              gcongr
          _ = _ := by ring
      refine ⟨main, K, ?_, ?_, main⟩
      · obtain ⟨i, hi⟩ := hNF.1
        rw [← hi]; exact (hg i).1
      · rw [hK]
        refine Finset.sum_nonneg fun i _ => ?_
        have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, |f j x0| := Finset.prod_nonneg fun j _ => abs_nonneg _
        have := (hg i).2.1
        positivity
