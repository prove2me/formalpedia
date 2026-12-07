-- Prove2me | solution 1 for P05B_FiniteKernelHybridBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:10:32.538532+00:00
-- url     : https://prove2.me/submissions/dc950179-089b-4c1c-b45b-e4ee8b6e74cd

import Definitions.hex_c4.hex_8b.Def_P05B_FiniteKernelEvolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace P05BHybrid

open P05B

/-- Applying the same stochastic kernel cannot increase finite total variation. -/
theorem tv_postKernel_le {α β : Type} [Fintype α] [Fintype β]
    (μ ν : α → ℝ) (K : α → β → ℝ) (hK : IsKernel K) :
    tv (postKernel μ K) (postKernel ν K) ≤ tv μ ν := by
  classical
  have hpoint (b : β) :
      |postKernel μ K b - postKernel ν K b| ≤
        ∑ a, |μ a - ν a| * K a b := by
    have hdiff : postKernel μ K b - postKernel ν K b =
        ∑ a, (μ a - ν a) * K a b := by
      simp only [postKernel, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ a, (μ a - ν a) * K a b| ≤ ∑ a, |(μ a - ν a) * K a b| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, |μ a - ν a| * K a b := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [abs_mul, abs_of_nonneg (hK.1 a b)]
  have htotal : (∑ b, ∑ a, |μ a - ν a| * K a b) = ∑ a, |μ a - ν a| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.mul_sum, hK.2 a, mul_one]
  unfold tv
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    (∑ b, |postKernel μ K b - postKernel ν K b|) ≤
        ∑ b, ∑ a, |μ a - ν a| * K a b :=
      Finset.sum_le_sum fun b hb => hpoint b
    _ = ∑ a, |μ a - ν a| := htotal

theorem tv_triangle {α : Type} [Fintype α] (p q r : α → ℝ) :
    tv p r ≤ tv p q + tv q r := by
  unfold tv
  calc
    (1 / 2 : ℝ) * ∑ a, |p a - r a|
      ≤ (1 / 2 : ℝ) * ∑ a, (|p a - q a| + |q a - r a|) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum fun a ha => abs_sub_le (p a) (q a) (r a)
        · norm_num
    _ = (1 / 2 : ℝ) * ∑ a, |p a - q a| +
        (1 / 2 : ℝ) * ∑ a, |q a - r a| := by
        rw [Finset.sum_add_distrib, mul_add]


theorem tv_kernelChange_le {α β : Type} [Fintype α] [Fintype β]
    (μ : α → ℝ) (K L : α → β → ℝ) (hμ : ∀ a, 0 ≤ μ a) :
    tv (postKernel μ K) (postKernel μ L) ≤ weightedKernelTV μ K L := by
  classical
  have hpoint (b : β) :
      |postKernel μ K b - postKernel μ L b| ≤
        ∑ a, μ a * |K a b - L a b| := by
    have hdiff : postKernel μ K b - postKernel μ L b =
        ∑ a, μ a * (K a b - L a b) := by
      simp only [postKernel, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ a, μ a * (K a b - L a b)| ≤ ∑ a, |μ a * (K a b - L a b)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, μ a * |K a b - L a b| := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [abs_mul, abs_of_nonneg (hμ a)]
  unfold tv weightedKernelTV
  calc
    (1 / 2 : ℝ) * ∑ b, |postKernel μ K b - postKernel μ L b| ≤
        (1 / 2 : ℝ) * ∑ b, ∑ a, μ a * |K a b - L a b| := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => hpoint b) (by norm_num)
    _ = ∑ a, μ a * ((1 / 2 : ℝ) * ∑ b, |K a b - L a b|) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.mul_sum]
      ring


theorem evolve_nonneg {α : Type} [Fintype α] (μ : α → ℝ)
    (K : ℕ → α → α → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hK : ∀ n, IsKernel (K n)) : ∀ n a, 0 ≤ evolve μ K n a := by
  intro n
  induction n with
  | zero => exact hμ
  | succ n ih =>
      intro b
      exact Finset.sum_nonneg fun a ha => mul_nonneg (ih a) ((hK n).1 a b)

theorem finite_hybrid_bound {α : Type} [Fintype α]
    (μ ν : α → ℝ) (K L : ℕ → α → α → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hK : ∀ n, IsKernel (K n))
    (hL : ∀ n, IsKernel (L n)) (n : ℕ) :
    tv (evolve μ K n) (evolve ν L n) ≤
      tv μ ν + ∑ i ∈ Finset.range n, weightedKernelTV (evolve μ K i) (K i) (L i) := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      calc
        tv (evolve μ K (n + 1)) (evolve ν L (n + 1)) ≤
            tv (postKernel (evolve μ K n) (K n)) (postKernel (evolve μ K n) (L n)) +
              tv (postKernel (evolve μ K n) (L n)) (postKernel (evolve ν L n) (L n)) :=
          tv_triangle _ _ _
        _ ≤ weightedKernelTV (evolve μ K n) (K n) (L n) +
              tv (evolve μ K n) (evolve ν L n) :=
          add_le_add (tv_kernelChange_le _ _ _ (evolve_nonneg μ K hμ hK n))
            (tv_postKernel_le _ _ _ (hL n))
        _ ≤ tv μ ν + (∑ i ∈ Finset.range n, weightedKernelTV (evolve μ K i) (K i) (L i)) +
              weightedKernelTV (evolve μ K n) (K n) (L n) := by linarith

#print axioms finite_hybrid_bound

#print axioms tv_postKernel_le

end P05BHybrid

theorem solution {α : Type} [Fintype α]
    (μ ν : α → ℝ) (K L : ℕ → α → α → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hK : ∀ n, P05B.IsKernel (K n))
    (hL : ∀ n, P05B.IsKernel (L n)) (n : ℕ) :
    P05B.tv (P05BHybrid.evolve μ K n) (P05BHybrid.evolve ν L n) ≤
      P05B.tv μ ν + ∑ i ∈ Finset.range n,
        P05B.weightedKernelTV (P05BHybrid.evolve μ K i) (K i) (L i) :=
  P05BHybrid.finite_hybrid_bound μ ν K L hμ hK hL n
