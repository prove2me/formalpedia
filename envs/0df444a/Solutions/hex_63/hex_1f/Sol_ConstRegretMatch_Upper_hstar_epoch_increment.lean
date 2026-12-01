-- Prove2me | solution 1 for ConstRegretMatch.Upper.hstar_epoch_increment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:02:56.978971+00:00
-- url     : https://prove2.me/submissions/a886aeeb-667f-4328-9125-1b485cb243c4

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving
import Theorems.hex_5a.hex_86.Thm_ConstRegretMatch_Upper_hstar_post_eq
import Theorems.hex_01.hex_f8.Thm_ConstRegretMatch_Upper_epoch_matches_le_arrivals

open ConstRegretMatch.Upper

namespace HstarIncr

variable {n d : ℕ}

lemma sum_between (ω : ℕ → Fin n) (a b : ℕ) :
    ∑ i, arrivalsBetween ω a b i = b - a := by
  unfold arrivalsBetween
  rw [← Finset.card_eq_sum_card_fiberwise (f := ω) (fun x _ => Finset.mem_univ (ω x))]
  simp

lemma le_sum_of_feasible (N : MatchingNetwork n d) (u : Fin n → ℕ) (y : Fin d → ℕ)
    (hy : StaticFeasible N u y) (m : Fin d) : y m ≤ ∑ i, u i := by
  obtain ⟨i, hi⟩ : (N.A m).Nonempty := by
    have := N.two_le_card m
    rw [← Finset.card_pos]; omega
  have h1 : y m ≤ ∑ m', N.inc i m' * y m' := by
    have : N.inc i m * y m ≤ ∑ m', N.inc i m' * y m' :=
      Finset.single_le_sum (f := fun m' => N.inc i m' * y m') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ m)
    simpa [MatchingNetwork.inc, hi] using this
  calc y m ≤ u i := h1.trans (hy i)
    _ ≤ ∑ i, u i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma hstar_le_zero (N : MatchingNetwork n d) (z : Fin d → ℝ) (s θ : Fin n → ℝ)
    (u : Fin n → ℕ) : hstar N z s θ u ≤ ∑ i ∈ Qzero s, θ i * (u i : ℝ) := by
  unfold hstar
  apply Finset.min'_le
  exact Finset.mem_insert_self _ _

end HstarIncr

open HstarIncr

theorem solution {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (hr : IsMatchValues r) (z : Fin d → ℝ) (s : Fin n → ℝ) (θ : Fin n → ℝ)
    (hθ : IsSPPDual N r z s θ) (hθ0 : ∀ i, 0 ≤ θ i) (Θ : ℝ) (hΘ : ∀ i, θ i ≤ Θ)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ m, r m ≤ R)
    (sel : (Fin n → ℕ) → Fin d → ℕ) (hsel : IsResolvingSelection N r (Mzero z) sel)
    (τ k : ℕ) (ω : ℕ → Fin n) :
    hstar N z s θ (epochQueue N sel (Qplus s) τ (k + 1) ω) ≤
        hstar N z s θ (epochQueue N sel (Qplus s) τ k ω) + Θ * τ ∧
      hstar N z s θ (epochQueue N sel (Qplus s) τ k ω) ≤
        hstar N z s θ (epochQueue N sel (Qplus s) τ (k + 1) ω) + R * τ := by
  set q := epochQueue N sel (Qplus s) τ k ω with hq
  set p := postMatch N sel (Qplus s) q with hp
  set a := fun i => arrivalsBetween ω (k * τ) ((k + 1) * τ) i with ha
  have hq1 : epochQueue N sel (Qplus s) τ (k + 1) ω = fun i => p i + a i := rfl
  set q1 := epochQueue N sel (Qplus s) τ (k + 1) ω with hq1def
  have hsum_a : (∑ i, (a i : ℝ)) = τ := by
    have := sum_between ω (k * τ) ((k + 1) * τ)
    have h2 : (k + 1) * τ - k * τ = τ := by rw [Nat.add_mul, one_mul]; omega
    rw [h2] at this
    exact_mod_cast this
  have hh := (hstar_post_eq N r z s θ hθ sel hsel q).2
  have hh1 := (hstar_post_eq N r z s θ hθ sel hsel q1).2
  -- h(q) = Σ_{Q0} θ p
  have hQ0a : ∑ i ∈ Qzero s, θ i * (a i : ℝ) ≤ Θ * τ := by
    calc ∑ i ∈ Qzero s, θ i * (a i : ℝ) ≤ ∑ i, θ i * (a i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg (hθ0 i) (Nat.cast_nonneg _))
      _ ≤ ∑ i, Θ * (a i : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_right (hΘ i) (Nat.cast_nonneg _)
      _ = Θ * τ := by rw [← Finset.mul_sum, hsum_a]
  constructor
  · calc hstar N z s θ q1 ≤ ∑ i ∈ Qzero s, θ i * (q1 i : ℝ) := hstar_le_zero N z s θ q1
      _ = ∑ i ∈ Qzero s, θ i * (p i : ℝ) + ∑ i ∈ Qzero s, θ i * (a i : ℝ) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [hq1]; push_cast; ring
      _ ≤ hstar N z s θ q + Θ * τ := by rw [← hh]; linarith
  · -- lower bound: h(q1) = Σ_{Q0} θ (q1 - M y) = Σ_{Q0} θ q1 - r·y
    obtain ⟨hf, h0, -⟩ := hsel q1
    set y := sel q1
    have hnum : (∑ m, (y m : ℝ)) ≤ τ := by
      have := epoch_matches_le_arrivals N r hr z s sel hsel τ k ω
      have h2 : (∑ i, arrivalsBetween ω (k * τ) ((k + 1) * τ) i) = τ := by
        rw [sum_between]; rw [Nat.add_mul, one_mul]; omega
      rw [h2] at this
      exact_mod_cast this
    have hp1 : ∀ i ∈ Qzero s, (postMatch N sel (Qplus s) q1 i : ℝ) =
        (q1 i : ℝ) - ∑ m, N.M i m * (y m : ℝ) := by
      intro i hi
      have hi' : i ∉ Qplus s := by
        intro h
        rw [Qzero, Finset.mem_filter] at hi
        rw [Qplus, Finset.mem_filter] at h
        exact hi.2 h.2
      simp only [postMatch, hi', if_false]
      rw [Nat.cast_sub (hf i)]
      push_cast
      simp [MatchingNetwork.M, y]
    -- Σ_{Q0} θ (M y) = r · y
    have hry : ∑ i ∈ Qzero s, θ i * ∑ m, N.M i m * (y m : ℝ) = ∑ m, r m * (y m : ℝ) := by
      have hQ : ∑ i ∈ Qzero s, θ i * ∑ m, N.M i m * (y m : ℝ) =
          ∑ i, θ i * ∑ m, N.M i m * (y m : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < s j)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun j => 0 < s j), θ i * ∑ m, N.M i m * (y m : ℝ) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hθ.1 i (by simpa [Qplus] using hi)]; ring
        rw [h1, zero_add]; rfl
      rw [hQ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m ∈ Mzero z
      · rw [h0 m hm]; simp
      · have hm' : m ∈ Mplus z := by simpa [Mzero, Mplus] using hm
        rw [← hθ.2 m hm', Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
    have hval : hstar N z s θ q1 =
        ∑ i ∈ Qzero s, θ i * (p i : ℝ) + ∑ i ∈ Qzero s, θ i * (a i : ℝ) - ∑ m, r m * (y m : ℝ) := by
      rw [hh1, ← hry, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i hi
      rw [hp1 i hi, hq1]; push_cast; ring
    have ha0 : 0 ≤ ∑ i ∈ Qzero s, θ i * (a i : ℝ) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hθ0 i) (Nat.cast_nonneg _))
    have hryR : ∑ m, r m * (y m : ℝ) ≤ R * τ := by
      calc ∑ m, r m * (y m : ℝ) ≤ ∑ m, R * (y m : ℝ) := by
            apply Finset.sum_le_sum; intro m _
            exact mul_le_mul_of_nonneg_right (hR m) (Nat.cast_nonneg _)
        _ = R * ∑ m, (y m : ℝ) := by rw [Finset.mul_sum]
        _ ≤ R * τ := by
            exact mul_le_mul_of_nonneg_left hnum hR0
    rw [hh] at *
    linarith
