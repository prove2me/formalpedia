-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P15.sine_overlap_estimate
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:27:28.627728+00:00
-- url     : https://prove2.me/submissions/572a9f2c-d95e-431a-901d-c1ac9e0206cb

import Definitions.hex_c7.hex_79.Def_QAlgorithms_Papers_Independent_Extend50_P15

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open QAlgorithms.Papers.Independent.Extend50.P15

namespace SineOverlapAux

/-- Full-period cosine sum vanishes. -/
lemma cos_full_period (M : ℕ) (hM : 1 ≤ M) (x : ℝ) :
    ∑ k ∈ Finset.range (M + 1), Real.cos (x + 2 * Real.pi * (k : ℝ) / ((M : ℝ) + 1)) = 0 := by
  have hN : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set β : ℝ := 2 * Real.pi / ((M : ℝ) + 1) with hβ
  have hsin : 0 < Real.sin (β / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hβ]; positivity
    · rw [hβ]
      have h1 : (2 : ℝ) ≤ (M : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      rw [div_lt_iff₀ two_pos, div_lt_iff₀ hN]
      nlinarith [Real.pi_pos]
  let f : ℕ → ℝ := fun k => Real.sin (x + (k : ℝ) * β - β / 2)
  have hterm : ∀ k : ℕ, f (k + 1) - f k =
      2 * Real.sin (β / 2) * Real.cos (x + 2 * Real.pi * (k : ℝ) / ((M : ℝ) + 1)) := by
    intro k
    have e1 : x + ((k + 1 : ℕ) : ℝ) * β - β / 2 = (x + (k : ℝ) * β) + β / 2 := by
      push_cast; ring
    have e2 : x + (k : ℝ) * β - β / 2 = (x + (k : ℝ) * β) - β / 2 := rfl
    have e3 : x + 2 * Real.pi * (k : ℝ) / ((M : ℝ) + 1) = x + (k : ℝ) * β := by
      rw [hβ]; field_simp
    simp only [f]
    rw [e1, e2, e3, Real.sin_add, Real.sin_sub]
    ring
  have htel := Finset.sum_range_sub f (M + 1)
  have hend : f (M + 1) = f 0 := by
    simp only [f]
    have : x + ((M + 1 : ℕ) : ℝ) * β - β / 2 = (x + ((0 : ℕ) : ℝ) * β - β / 2) + 2 * Real.pi := by
      rw [hβ]; push_cast; field_simp; ring
    rw [this, Real.sin_add_two_pi]
  rw [hend, sub_self] at htel
  simp_rw [hterm] at htel
  rw [← Finset.mul_sum] at htel
  have h2 : (2 * Real.sin (β / 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp htel).resolve_left h2

end SineOverlapAux

open SineOverlapAux in
theorem solution (n0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M0 : ℕ, max 1 (4 * n0 + 1) ≤ M0 ∧
      ∀ M : ℕ, M0 ≤ M → ∀ delta : ℤ, |delta| ≤ (n0 : ℤ) →
        sineOverlapError n0 M delta ≤
          (1 / 2 : ℝ) * (Real.pi * (delta : ℝ) / ((M : ℝ) + 1)) ^ 2 +
            C / (M : ℝ) ^ 3 := by
  refine ⟨50 * (n0 : ℝ) ^ 3 * Real.pi ^ 2 + 1, by positivity, 4 * n0 + 1, by omega, ?_⟩
  intro M hM delta hdelta
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  set N : ℝ := (M : ℝ) + 1 with hNdef
  have hN : 0 < N := by positivity
  set θ : ℝ := Real.pi * (delta : ℝ) / N with hθ
  set φ : ℕ → ℝ := fun k => Real.pi * (2 * (k : ℝ) + 1 + (delta : ℝ)) / N with hφ
  set g : ℕ → ℝ := fun k => Real.cos θ - Real.cos (φ k) with hg
  have hδR : |(delta : ℝ)| ≤ (n0 : ℝ) := by exact_mod_cast hdelta
  have hδ1 : -(n0 : ℝ) ≤ (delta : ℝ) := (abs_le.mp hδR).1
  have hδ2 : (delta : ℝ) ≤ (n0 : ℝ) := (abs_le.mp hδR).2
  -- termwise lower bound
  have hterm : ∀ k : ℕ, g k / N ≤
      Real.sqrt (sineCoefficient M (k : ℤ) * sineCoefficient M ((k : ℤ) + delta)) := by
    intro k
    set a : ℝ := Real.pi * (2 * ((k : ℤ) : ℝ) + 1) / (2 * ((M : ℝ) + 1))
    set b : ℝ := Real.pi * (2 * (((k : ℤ) + delta : ℤ) : ℝ) + 1) / (2 * ((M : ℝ) + 1))
    have hprod : sineCoefficient M (k : ℤ) * sineCoefficient M ((k : ℤ) + delta)
        = (2 / N * (Real.sin a * Real.sin b)) ^ 2 := by
      simp only [sineCoefficient, a, b, hNdef]; ring
    rw [hprod, Real.sqrt_sq_eq_abs]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    have hab : a - b = -θ := by
      simp only [a, b, hθ, hNdef]; push_cast; field_simp; ring
    have hapb : a + b = φ k := by
      simp only [a, b, hφ, hNdef]; push_cast; field_simp; ring
    have : Real.cos θ - Real.cos (φ k) = 2 * (Real.sin a * Real.sin b) := by
      rw [← hapb, ← Real.cos_neg θ, ← hab, Real.cos_sub, Real.cos_add]; ring
    simp only [hg]
    rw [this]; field_simp
  -- each boundary term is small
  set K : ℝ := (5 * (n0 : ℝ) * Real.pi) ^ 2 / 2 / N ^ 2 with hK
  have hcosle : ∀ ψ : ℝ, |ψ| ≤ 5 * (n0 : ℝ) * Real.pi / N → 1 - Real.cos ψ ≤ K := by
    intro ψ hψ
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ψ)
    have h2 : ψ ^ 2 ≤ (5 * (n0 : ℝ) * Real.pi / N) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hψ 2
    have : K = (5 * (n0 : ℝ) * Real.pi / N) ^ 2 / 2 := by rw [hK]; ring
    rw [this]; linarith
  have hcosθ : Real.cos θ ≤ 1 := Real.cos_le_one _
  have hA : ∀ k ∈ Finset.Ico 0 (2 * n0), g k ≤ K := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk' : (k : ℝ) + 1 ≤ 2 * (n0 : ℝ) := by exact_mod_cast hk.2
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have := hcosle (φ k) (by
      simp only [hφ]
      rw [abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN, abs_mul,
        abs_of_pos Real.pi_pos, mul_comm]
      apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
      rw [abs_le]; constructor <;> linarith)
    simp only [hg]; linarith
  have hB : ∀ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k ≤ K := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : (M : ℝ) - 2 * n0 + 1 ≤ (k : ℝ) := by
      have : M - 2 * n0 + 1 ≤ k := hk.1
      have h2 : (((M - 2 * n0 : ℕ) : ℝ)) = (M : ℝ) - 2 * n0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have : ((M - 2 * n0 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      push_cast at this; rw [h2] at this; linarith
    have hk2 : (k : ℝ) ≤ M := by exact_mod_cast (show k ≤ M by omega)
    have hφk : Real.cos (φ k) = Real.cos (φ k - 2 * Real.pi) := by
      rw [Real.cos_sub_two_pi]
    have := hcosle (φ k - 2 * Real.pi) (by
      have e : φ k - 2 * Real.pi =
          Real.pi * (2 * (k : ℝ) + 1 + (delta : ℝ) - 2 * N) / N := by
        simp only [hφ]; field_simp
      rw [e, abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN, abs_mul,
        abs_of_pos Real.pi_pos, mul_comm]
      apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
      rw [abs_le, hNdef]; constructor <;> linarith)
    simp only [hg]; rw [hφk]; linarith
  -- full period identity
  have hfull : ∑ k ∈ Finset.range (M + 1), g k = (M + 1 : ℝ) * Real.cos θ := by
    have hc := cos_full_period M hM1 (Real.pi * (1 + (delta : ℝ)) / N)
    have hφeq : ∀ k : ℕ, φ k = Real.pi * (1 + (delta : ℝ)) / N +
        2 * Real.pi * (k : ℝ) / ((M : ℝ) + 1) := by
      intro k; simp only [hφ, hNdef]; field_simp; ring
    simp only [hg, Finset.sum_sub_distrib, hφeq, hc, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; ring
  -- split the range
  have hsplit : ∑ k ∈ Finset.range (M + 1), g k =
      ∑ k ∈ Finset.Ico 0 (2 * n0), g k + ∑ k ∈ Finset.Icc (2 * n0) (M - 2 * n0), g k +
        ∑ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k := by
    rw [Finset.range_eq_Ico]
    have hI : Finset.Icc (2 * n0) (M - 2 * n0) = Finset.Ico (2 * n0) (M - 2 * n0 + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_consecutive _ (by omega) (by omega),
      Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hSA : ∑ k ∈ Finset.Ico 0 (2 * n0), g k ≤ (2 * n0 : ℕ) * K := by
    have := Finset.sum_le_card_nsmul _ _ _ hA
    simpa [nsmul_eq_mul] using this
  have hSB : ∑ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k ≤ (2 * n0 : ℕ) * K := by
    have := Finset.sum_le_card_nsmul _ _ _ hB
    have hc : (Finset.Ico (M - 2 * n0 + 1) (M + 1)).card = 2 * n0 := by
      rw [Nat.card_Ico]; omega
    rw [hc] at this; simpa [nsmul_eq_mul] using this
  -- main estimate
  have hsum : ∑ k ∈ Finset.Icc (2 * n0) (M - 2 * n0), g k / N ≤
      ∑ k ∈ Finset.Icc (2 * n0) (M - 2 * n0),
        Real.sqrt (sineCoefficient M (k : ℤ) * sineCoefficient M ((k : ℤ) + delta)) :=
    Finset.sum_le_sum fun k _ => hterm k
  have hcos1 : 1 - Real.cos θ ≤ (1 / 2 : ℝ) * θ ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ); linarith
  unfold sineOverlapError
  rw [← Finset.sum_div] at hsum
  have hIcc : ∑ k ∈ Finset.Icc (2 * n0) (M - 2 * n0), g k =
      N * Real.cos θ - ∑ k ∈ Finset.Ico 0 (2 * n0), g k -
        ∑ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k := by
    rw [hNdef]; linarith [hsplit, hfull]
  rw [hIcc] at hsum
  have hKN : (2 * n0 : ℕ) * K * 2 / N ≤ (50 * (n0 : ℝ) ^ 3 * Real.pi ^ 2 + 1) / (M : ℝ) ^ 3 := by
    rw [hK]
    have hMN : (M : ℝ) ≤ N := by rw [hNdef]; linarith
    have hM3 : (M : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hMpos.le hMN 3
    have e : ((2 * n0 : ℕ) : ℝ) * ((5 * (n0 : ℝ) * Real.pi) ^ 2 / 2 / N ^ 2) * 2 / N
        = 50 * (n0 : ℝ) ^ 3 * Real.pi ^ 2 / N ^ 3 := by
      push_cast; field_simp; ring
    rw [e]
    calc 50 * (n0 : ℝ) ^ 3 * Real.pi ^ 2 / N ^ 3
        ≤ 50 * (n0 : ℝ) ^ 3 * Real.pi ^ 2 / (M : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hM3
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hdiv : (N * Real.cos θ - ∑ k ∈ Finset.Ico 0 (2 * n0), g k -
        ∑ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k) / N
      = Real.cos θ - (∑ k ∈ Finset.Ico 0 (2 * n0), g k +
        ∑ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k) / N := by
    field_simp; ring
  rw [hdiv] at hsum
  have hfrac : (∑ k ∈ Finset.Ico 0 (2 * n0), g k +
        ∑ k ∈ Finset.Ico (M - 2 * n0 + 1) (M + 1), g k) / N ≤ (2 * n0 : ℕ) * K * 2 / N := by
    apply div_le_div_of_nonneg_right _ hN.le; linarith
  have hθeq : θ = Real.pi * (delta : ℝ) / ((M : ℝ) + 1) := rfl
  linarith
