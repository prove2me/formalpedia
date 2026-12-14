-- Prove2me | solution 1 for Riemann1859.euler_product
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T11:50:09.863043+00:00
-- url     : https://prove2.me/submissions/5150bee1-d90a-4f04-b284-33c6fcbbae01

import Definitions.hex_a1.hex_9c.Def_Riemann1859_Defs
import Mathlib

namespace Riemann1859.Lib

open Riemann1859 Complex

/-- Riemann: nontrivial zeros lie in `0 < Re s < 1`. -/
theorem critical_strip (s : ℂ) (hz : riemannZeta s = 0) (hnt : ¬∃ n : ℕ, s = -2 * (n + 1))
    (h1 : s ≠ 1) : 0 < s.re ∧ s.re < 1 := by
  have hlt : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  refine ⟨?_, hlt⟩
  by_contra hle
  push Not at hle
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by simp [hw]; linarith
  have hwn : ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw1 : w ≠ 1 := by
    intro h; apply hs0; linear_combination -h + hw
  have key := riemannZeta_one_sub hwn hw1
  have hsw : 1 - w = s := by rw [hw]; ring
  rw [hsw, hz] at key
  have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hwn
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hP : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
    (by intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr hpi
  have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
    by_contra hc
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hG) hc) hzw)
      key.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwk : w = 2 * k + 1 := by
    have := hk
    field_simp at this
    exact this
  have hk0 : 0 ≤ k := by
    have := congrArg Complex.re hwk
    simp at this
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; apply hs0; linear_combination -hwk + hw
  · apply hnt
    refine ⟨m - 1, ?_⟩
    have : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    push_cast at hwk
    linear_combination -hwk + hw

lemma xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta s) := by
  have h1' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

@[simp] lemma xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] lemma xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]; ring

theorem differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

lemma xi_eq_zero_iff_of_re_pos {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have hG : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [xi_eq s h0 h1, riemannZeta_def_of_ne_zero h0, div_eq_zero_iff]
  simp [h0, hs1, hG]

lemma xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · rw [Ne, xi_eq_zero_iff_of_re_pos (by linarith) h1]
    exact riemannZeta_ne_zero_of_one_le_re hs

/-- The zeros of `ξ` are exactly the nontrivial zeros of `ζ`. -/
theorem xi_eq_zero_iff (s : ℂ) : xi s = 0 ↔ IsNontrivialZero s := by
  constructor
  · intro hx
    have hlt : s.re < 1 := by
      by_contra h; exact xi_ne_zero_of_one_le_re (not_lt.mp h) hx
    have hpos : 0 < s.re := by
      by_contra h
      apply xi_ne_zero_of_one_le_re (s := 1 - s) (by simp; linarith)
      rw [xi_one_sub]; exact hx
    have h1 : s ≠ 1 := by rintro rfl; simp at hlt
    refine ⟨(xi_eq_zero_iff_of_re_pos hpos h1).mp hx, ?_, h1⟩
    rintro ⟨n, rfl⟩
    simp at hpos
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  · rintro ⟨hz, hnt, h1⟩
    have := critical_strip s hz hnt h1
    exact (xi_eq_zero_iff_of_re_pos this.1 h1).mpr hz

/-- Riemann's symmetry: `ρ ↦ 1 - ρ` maps nontrivial zeros to nontrivial zeros. -/
theorem zero_one_sub {s : ℂ} (h : IsNontrivialZero s) : IsNontrivialZero (1 - s) := by
  rw [← xi_eq_zero_iff, xi_one_sub, xi_eq_zero_iff]; exact h

/-- Nontrivial zeros come in conjugate pairs. -/
theorem zero_conj {s : ℂ} (h : IsNontrivialZero s) : IsNontrivialZero ((starRingEnd ℂ) s) := by
  obtain ⟨hz, hnt, h1⟩ := h
  refine ⟨by rw [riemannZeta_conj, hz, map_zero], ?_, ?_⟩
  · rintro ⟨n, hn⟩
    apply hnt; refine ⟨n, ?_⟩
    have := congrArg (starRingEnd ℂ) hn
    simpa [map_ofNat] using this
  · intro hc; apply h1
    have := congrArg (starRingEnd ℂ) hc
    simpa using this

/-- Mathlib's Riemann Hypothesis is the statement that every zero of `ξ` has real part `1/2`. -/
theorem riemannHypothesis_iff_xi : RiemannHypothesis ↔ ∀ s, xi s = 0 → s.re = 1 / 2 := by
  constructor
  · intro h s hs
    obtain ⟨hz, hnt, h1⟩ := (xi_eq_zero_iff s).mp hs
    exact h s hz hnt h1
  · intro h s hz hnt h1
    exact h s ((xi_eq_zero_iff s).mpr ⟨hz, hnt, h1⟩)

/-- Only finitely many nontrivial zeros have `|Im ρ| ≤ T`. -/
theorem zerosAbsUpTo_finite (T : ℝ) : (zerosAbsUpTo T).Finite := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-T) T) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (hK.inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨⟨hz, hnt, h1⟩, hT⟩
  have := critical_strip ρ hz hnt h1
  refine ⟨⟨⟨this.1.le, this.2.le⟩, abs_le.mp hT⟩, hz⟩

theorem zerosUpTo_finite (T : ℝ) : (zerosUpTo T).Finite := by
  refine (zerosAbsUpTo_finite T).subset ?_
  rintro ρ ⟨h, h0, hT⟩
  exact ⟨h, abs_le.mpr ⟨by linarith, hT⟩⟩

end Riemann1859.Lib

open Riemann1859 Complex Filter Topology

theorem solution (s : ℂ) (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s := by
  rw [riemannZeta_eulerProduct_tprod hs, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
