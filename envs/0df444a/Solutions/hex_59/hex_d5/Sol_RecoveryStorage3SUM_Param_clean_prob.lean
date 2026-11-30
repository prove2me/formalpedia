-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.clean_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:31.271647+00:00
-- url     : https://prove2.me/submissions/218da4ac-4579-4356-aac9-7537fbbde112

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Theorems.hex_a3.hex_f1.Thm_RecoveryStorage3SUM_Adaptive_lemma_2_2

set_option autoImplicit false

namespace RS3_PA_clean_prob
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param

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

theorem main (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (Rp : ℕ),
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ⊆ A → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifProb (primeSpaceP Rp) (fun p => ¬ CleanFor B R p c) ≤
        C * R.card * B.card * Real.log ((A.card : ℝ) + 2) / Rp := by
  obtain ⟨C₂, hC₂, hL⟩ := lemma_2_2 (2 * H + 1) (κ + 5)
  refine ⟨C₂, hC₂, ?_⟩
  intro A B R c P hA hB hc hRA hP2n hP5
  set n := A.card with hndef
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP2n
  have hPpos : (0 : ℝ) < P := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hPup : (P : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
    have h3 : ((n : ℝ) + 2) ^ 5 ≤ ((n : ℝ) + 2) ^ (κ + 5) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : ((n : ℝ) + 2) ^ (κ + 5) ≤ ((2 * H + 1 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
      have : (1 : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
      nlinarith [pow_pos (show (0:ℝ) < n + 2 by linarith) (κ + 5)]
    linarith
  set S := primeSpaceP P with hSdef
  have hsupp : (Finset.Icc ⌈(P : ℝ)⌉₊ ⌊2 * (P : ℝ)⌋₊).filter Nat.Prime = S := by
    have e1 : ⌈(P : ℝ)⌉₊ = P := Nat.ceil_natCast P
    have e2 : ⌊2 * (P : ℝ)⌋₊ = 2 * P := by
      rw [show (2 : ℝ) * (P : ℝ) = ((2 * P : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [e1, e2, hSdef]
    unfold primeSpaceP
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      rintro rfl
      exact Nat.not_prime_mul (by norm_num) (by omega) h3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2.le⟩, h3⟩
  have hterm : ∀ x ∈ markedSet R B, x ≠ c →
      unifProb S (fun p => (p : ℤ) ∣ x - c) ≤ C₂ * Real.log ((n : ℝ) + 2) / P := by
    intro x hx hne
    have := hL n (P : ℝ) x c hne (pb_marked H κ n A B R hRA hA hB x hx)
      (pb_mono H κ n c hc) hP2 hPup
    rw [hsupp] at this
    exact this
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
      rw [hSdef] at hpS; unfold primeSpaceP at hpS
      exact (Finset.mem_filter.mp hpS).2.pos
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨hpS, res_dvd p hpp x c hres⟩
  have hMcard : (M.card : ℝ) ≤ (R.card : ℝ) * B.card := by
    have h1 : M.card ≤ R.card * B.card := by
      calc M.card ≤ (markedSet R B).card := Finset.card_erase_le
        _ ≤ (R ×ˢ B).card := by unfold markedSet; exact Finset.card_image_le
        _ = R.card * B.card := Finset.card_product _ _
    exact_mod_cast h1
  have hlog2 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  calc unifProb S (fun p => ¬ CleanFor B R p c)
      ≤ ∑ x ∈ M, unifProb S (fun p => (p : ℤ) ∣ x - c) := hunion
    _ ≤ ∑ _x ∈ M, C₂ * Real.log ((n : ℝ) + 2) / P := by
        apply Finset.sum_le_sum
        intro x hx
        exact hterm x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    _ = (M.card : ℝ) * (C₂ * Real.log ((n : ℝ) + 2) / P) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((R.card : ℝ) * B.card) * (C₂ * Real.log ((n : ℝ) + 2) / P) :=
        mul_le_mul_of_nonneg_right hMcard (div_nonneg (mul_nonneg hC₂.le hlog2) hPpos.le)
    _ = C₂ * R.card * B.card * Real.log ((n : ℝ) + 2) / P := by ring

end RS3_PA_clean_prob

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (Rp : ℕ),
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ⊆ A → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifProb (primeSpaceP Rp) (fun p => ¬ CleanFor B R p c) ≤
        C * R.card * B.card * Real.log ((A.card : ℝ) + 2) / Rp :=
  RS3_PA_clean_prob.main H κ
