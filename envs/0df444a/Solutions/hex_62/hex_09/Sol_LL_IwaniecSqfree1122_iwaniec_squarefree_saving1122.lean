-- Prove2me | solution 1 for LL_IwaniecSqfree1122.iwaniec_squarefree_saving1122
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:29:54.792671+00:00
-- url     : https://prove2.me/submissions/469cc03b-2cf4-4778-a280-231a5c9ff6bc

import Mathlib

open Finset Real

namespace Sol_LL_IwaniecSqfree1122

theorem zeta_summable (σ : ℝ) (hσ : 1 < σ) : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
  Real.summable_one_div_nat_rpow.2 hσ

theorem zeta_upper (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by
  set f : ℝ → ℝ := fun x => x ^ (-σ) with hf
  have hsum := zeta_summable σ hσ
  have anti : AntitoneOn f (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici, Nat.cast_one] at ha hb
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
  have hint : MeasureTheory.IntegrableOn f (Set.Ioi ((1 : ℕ) : ℝ)) := by
    simpa [hf] using integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) (c := 1) one_pos
  have hnn : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ f t := by
    intro t ht
    simp only [Set.mem_Ioi, Nat.cast_one] at ht
    exact Real.rpow_nonneg (by linarith) _
  have key := AntitoneOn.tsum_comp_add_le_integral 1 anti hint hnn
  have hI : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), f x = 1 / (σ - 1) := by
    simp only [hf, Nat.cast_one]
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    have : -σ + 1 ≠ 0 := by linarith
    have h2 : σ - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hfirst : ∑ i ∈ range 2, 1 / ((i : ℕ) : ℝ) ^ σ = 1 := by
    simp [Finset.sum_range_succ, Real.zero_rpow (by linarith : σ ≠ 0)]
  have htail : ∑' i : ℕ, 1 / (((i + 2 : ℕ)) : ℝ) ^ σ = ∑' n : ℕ, f ((n + 1 + 1 : ℕ) : ℝ) := by
    congr 1
    ext i
    simp only [hf]
    rw [Real.rpow_neg (by positivity), one_div]
  rw [← hsplit, hfirst, htail]
  calc 1 + ∑' n : ℕ, f ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 + 1 / (σ - 1) := by
        rw [← hI]; linarith
    _ = σ / (σ - 1) := by
        have h2 : σ - 1 ≠ 0 := by linarith
        field_simp
        ring

theorem norm_moebius_cast (n : ℕ) :
    ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ = if Squarefree n then (1 : ℝ) else 0 := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ArithmeticFunction.abs_moebius]
  split_ifs <;> simp

theorem four_not_dvd_of_squarefree {n : ℕ} (h : Squarefree n) : ¬ 4 ∣ n := by
  intro h4
  have : (2 * 2 : ℕ) ∣ n := by simpa using h4
  have := h 2 this
  simp at this

theorem squarefree_saving (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ ≤ (1 - (4 : ℝ) ^ (-σ)) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
  set g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ σ with hg
  have hgs : Summable g := zeta_summable σ hσ
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; positivity
  set e : ℕ → ℝ := fun n => if 4 ∣ n then g n else 0 with he
  have he0 : ∀ n, 0 ≤ e n := fun n => by simp only [he]; split_ifs <;> simp [hg0]
  have heg : ∀ n, e n ≤ g n := fun n => by simp only [he]; split_ifs <;> simp [hg0]
  have hes : Summable e := hgs.of_nonneg_of_le he0 heg
  set a : ℕ → ℝ := fun n => ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ with ha
  have hab : ∀ n, a n ≤ g n - e n := by
    intro n
    have hge := heg n
    by_cases h0 : n = 0
    · have h1 : a n = 0 := by subst h0; simp [ha]
      linarith
    by_cases hsq : Squarefree n
    · have h1 : a n = g n := by
        simp only [ha, hg, LSeries.norm_term_eq, if_neg h0, norm_moebius_cast, if_pos hsq,
          Complex.ofReal_re]
      have h2 : e n = 0 := by simp only [he]; rw [if_neg (four_not_dvd_of_squarefree hsq)]
      linarith
    · have h1 : a n = 0 := by
        simp only [ha, LSeries.norm_term_eq, if_neg h0, norm_moebius_cast, if_neg hsq, zero_div]
      linarith
  have has : Summable a := by
    refine (hgs.sub hes).of_nonneg_of_le (fun n => norm_nonneg _) hab
  have hE : ∑' n, e n = (4 : ℝ) ^ (-σ) * ∑' n, g n := by
    have hinj : Function.Injective (fun m : ℕ => 4 * m) := fun x y h => by simpa using h
    have hsupp : Function.support e ⊆ Set.range (fun m : ℕ => 4 * m) := by
      intro n hn
      simp only [Function.mem_support, he] at hn
      split_ifs at hn with h4
      · obtain ⟨m, rfl⟩ := h4; exact ⟨m, rfl⟩
      · exact absurd rfl hn
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    congr 1
    ext m
    simp only [he, hg, dvd_mul_right, if_true, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m), Real.rpow_neg (by norm_num)]
    field_simp
  calc ∑' n, a n ≤ ∑' n, (g n - e n) := has.tsum_le_tsum hab (hgs.sub hes)
    _ = ∑' n, g n - ∑' n, e n := hgs.tsum_sub hes
    _ = (1 - (4 : ℝ) ^ (-σ)) * ∑' n, g n := by rw [hE]; ring

end Sol_LL_IwaniecSqfree1122

theorem solution (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ ≤ (1 - (4 : ℝ) ^ (-σ)) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ := Sol_LL_IwaniecSqfree1122.squarefree_saving σ hσ
