-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.clean_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:09:53.912568+00:00
-- url     : https://prove2.me/submissions/017f55db-49d2-4ff1-a38a-e0f2b8d57f0e

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_a3.hex_f1.Thm_RecoveryStorage3SUM_Adaptive_lemma_2_2

set_option autoImplicit false

namespace RS3_P_clean
open RecoveryStorage3SUM.Adaptive

lemma res_dvd (p : ℕ) (hp : 0 < p) (x y : ℤ) (h : residue p x = residue p y) :
    (p : ℤ) ∣ x - y := by
  unfold residue at h
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 := Int.emod_nonneg x hp'
  have h2 := Int.emod_nonneg y hp'
  have h3 : x % (p : ℤ) = y % (p : ℤ) := by omega
  exact Int.ModEq.dvd (show Int.ModEq p y x from h3.symm)

lemma pb_mono (H κ n : ℕ) (x : ℤ) (h : PolyBounded H κ n x) :
    PolyBounded (2 * H + 1) (κ + 5) n x := by
  unfold PolyBounded at h ⊢
  have hb : (1 : ℤ) ≤ (n : ℤ) + 2 := by omega
  have hpow : ((n : ℤ) + 2) ^ κ ≤ ((n : ℤ) + 2) ^ (κ + 5) := pow_le_pow_right₀ hb (by omega)
  have hpos : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ κ := by positivity
  push_cast
  calc |x| ≤ (H : ℤ) * ((n : ℤ) + 2) ^ κ := h
    _ ≤ (2 * (H : ℤ) + 1) * ((n : ℤ) + 2) ^ κ :=
        mul_le_mul_of_nonneg_right (by omega) hpos
    _ ≤ (2 * (H : ℤ) + 1) * ((n : ℤ) + 2) ^ (κ + 5) :=
        mul_le_mul_of_nonneg_left hpow (by omega)

lemma pb_marked (H κ n : ℕ) (A B R : Finset ℤ) (hRA : R ⊆ A)
    (hA : ∀ a ∈ A, PolyBounded H κ n a) (hB : ∀ b ∈ B, PolyBounded H κ n b)
    (x : ℤ) (hx : x ∈ markedSet R B) : PolyBounded (2 * H + 1) (κ + 5) n x := by
  unfold markedSet at hx
  simp only [Finset.mem_image, Finset.mem_product] at hx
  obtain ⟨⟨r, b⟩, ⟨hr, hb⟩, rfl⟩ := hx
  have h1 := hA r (hRA hr)
  have h2 := hB b hb
  unfold PolyBounded at h1 h2 ⊢
  have hbb : (1 : ℤ) ≤ (n : ℤ) + 2 := by omega
  have hpow : ((n : ℤ) + 2) ^ κ ≤ ((n : ℤ) + 2) ^ (κ + 5) := pow_le_pow_right₀ hbb (by omega)
  have hpos : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ κ := by positivity
  have habs : |r + b| ≤ |r| + |b| := abs_add_le r b
  push_cast
  calc |r + b| ≤ 2 * (H : ℤ) * ((n : ℤ) + 2) ^ κ := by linarith
    _ ≤ (2 * (H : ℤ) + 1) * ((n : ℤ) + 2) ^ κ :=
        mul_le_mul_of_nonneg_right (by omega) hpos
    _ ≤ (2 * (H : ℤ) + 1) * ((n : ℤ) + 2) ^ (κ + 5) :=
        mul_le_mul_of_nonneg_left hpow (by omega)

theorem main (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ →
      unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) ≤
        C / Real.log A.card ^ 2 := by
  obtain ⟨C₂, hC₂, hL⟩ := lemma_2_2 (2 * H + 1) (κ + 5)
  refine ⟨8 * C₂, 8, by positivity, ?_⟩
  intro A B R c hn hBc hA hB hc hR
  set n := A.card with hndef
  unfold sampleSpace at hR
  rw [Finset.mem_powersetCard] at hR
  obtain ⟨hRA, hRc⟩ := hR
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  -- log facts
  have hl8 : (2 : ℝ) < Real.log n := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have : Real.log 8 ≤ Real.log n := Real.log_le_log (by norm_num) hn8
    linarith
  set l := Real.log (n : ℝ) with hl
  have hlpos : 0 < l := by linarith
  have hlogle : l ≤ n := by
    have := Real.log_le_sub_one_of_pos hnpos; linarith
  have hL2 : Real.log ((n : ℝ) + 2) ≤ 2 * l := by
    have : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  -- powers
  set Y := (n : ℝ) ^ (1 - δ) with hY
  set X := (n : ℝ) ^ (2 - δ) with hX
  have hY1 : 1 ≤ Y := Real.one_le_rpow hn1 (by linarith)
  have hXY : X = Y * n := by
    rw [hX, hY, show (2 : ℝ) - δ = (1 - δ) + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
  have hXn : (n : ℝ) ≤ X := by rw [hXY]; nlinarith
  have hX2 : X ≤ (n : ℝ) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (show 2 - δ ≤ (2 : ℝ) by linarith)
    rw [hX]; simpa using this
  have hXpos : 0 < X := by linarith
  -- the prime cutoff
  set P := primeLow n δ with hPdef
  have hPlo : X * l ^ 3 ≤ (P : ℝ) := by
    rw [hPdef]; unfold primeLow; exact Nat.le_ceil _
  have hPhi : (P : ℝ) ≤ X * l ^ 3 + 1 := by
    rw [hPdef]; unfold primeLow
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hP2 : (2 : ℝ) ≤ P := by
    have : (8 : ℝ) * 1 ≤ X * l ^ 3 := by
      apply mul_le_mul (by linarith) (one_le_pow₀ (by linarith)) (by norm_num) hXpos.le
    linarith
  have hP2n : 2 ≤ P := by exact_mod_cast hP2
  have hPpos : (0 : ℝ) < P := by linarith
  have hPup : (P : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
    have h1 : X * l ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
      apply mul_le_mul hX2 (pow_le_pow_left₀ hlpos.le hlogle 3) (by positivity) (by positivity)
    have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ 3 + 1 ≤ ((n : ℝ) + 2) ^ 5 := by 
      nlinarith [pow_pos hnpos 2, pow_pos hnpos 3, pow_pos hnpos 4]
    have h3 : ((n : ℝ) + 2) ^ 5 ≤ ((n : ℝ) + 2) ^ (κ + 5) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : ((n : ℝ) + 2) ^ (κ + 5) ≤ ((2 * H + 1 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
      have : (1 : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
      nlinarith [pow_pos (show (0:ℝ) < n + 2 by linarith) (κ + 5)]
    linarith
  -- support identification
  set S := primeSpace n δ with hSdef
  have hsupp : (Finset.Icc ⌈(P : ℝ)⌉₊ ⌊2 * (P : ℝ)⌋₊).filter Nat.Prime = S := by
    have e1 : ⌈(P : ℝ)⌉₊ = P := Nat.ceil_natCast P
    have e2 : ⌊2 * (P : ℝ)⌋₊ = 2 * P := by
      rw [show (2 : ℝ) * (P : ℝ) = ((2 * P : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [e1, e2, hSdef]
    unfold primeSpace
    rw [← hPdef]
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      rintro rfl
      exact Nat.not_prime_mul (by norm_num) (by omega) h3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2.le⟩, h3⟩
  -- one term
  have hterm : ∀ x ∈ markedSet R B, x ≠ c →
      unifProb S (fun p => (p : ℤ) ∣ x - c) ≤ C₂ * Real.log ((n : ℝ) + 2) / P := by
    intro x hx hne
    have := hL n (P : ℝ) x c hne (pb_marked H κ n A B R hRA hA hB x hx)
      (pb_mono H κ n c hc) hP2 hPup
    rw [hsupp] at this
    exact this
  -- union bound
  set M := (markedSet R B).erase c with hM
  have hunion : unifProb S (fun p => ¬ CleanFor B R p c) ≤
      ∑ x ∈ M, unifProb S (fun p => (p : ℤ) ∣ x - c) := by
    classical
    unfold unifProb
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← Nat.cast_sum]
    norm_cast
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpS, hpc⟩ := hp
    unfold CleanFor at hpc
    push Not at hpc
    obtain ⟨x, hx, hres, hne⟩ := hpc
    have hpp : 0 < p := by
      rw [hSdef] at hpS; unfold primeSpace at hpS
      exact (Finset.mem_filter.mp hpS).2.pos
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨hpS, res_dvd p hpp x c hres⟩
  -- count marked sums
  have hMcard : (M.card : ℝ) ≤ 4 * X := by
    have h1 : M.card ≤ R.card * B.card := by
      calc M.card ≤ (markedSet R B).card := Finset.card_erase_le
        _ ≤ (R ×ˢ B).card := by unfold markedSet; exact Finset.card_image_le
        _ = R.card * B.card := Finset.card_product _ _
    have h2 : R.card ≤ ⌈3 * Y⌉₊ := by rw [hRc]; unfold sampleSize; exact min_le_left _ _
    have h3 : (⌈3 * Y⌉₊ : ℝ) ≤ 3 * Y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : (M.card : ℝ) ≤ (R.card : ℝ) * n := by
      rw [← hBc]; exact_mod_cast h1
    have h5 : (R.card : ℝ) ≤ 3 * Y + 1 := le_trans (by exact_mod_cast h2) h3
    rw [hXY]
    nlinarith
  calc unifProb S (fun p => ¬ CleanFor B R p c)
      ≤ ∑ x ∈ M, unifProb S (fun p => (p : ℤ) ∣ x - c) := hunion
    _ ≤ ∑ _x ∈ M, C₂ * Real.log ((n : ℝ) + 2) / P := by
        apply Finset.sum_le_sum
        intro x hx
        exact hterm x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    _ = (M.card : ℝ) * (C₂ * Real.log ((n : ℝ) + 2) / P) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * X) * (C₂ * (2 * l) / (X * l ^ 3)) := by
        have hlog2 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
        apply mul_le_mul hMcard _ (div_nonneg (mul_nonneg hC₂.le hlog2) hPpos.le) (by linarith)
        apply div_le_div₀ (by nlinarith) _ (mul_pos hXpos (pow_pos hlpos 3)) hPlo
        exact mul_le_mul_of_nonneg_left hL2 hC₂.le
    _ = 8 * C₂ / l ^ 2 := by
        field_simp
        ring

end RS3_P_clean

open RecoveryStorage3SUM.Adaptive in
theorem solution (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ →
      unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) ≤
        C / Real.log A.card ^ 2 := RS3_P_clean.main H κ δ hδ₀ hδ₁
