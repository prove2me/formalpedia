-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_15_binary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:27:45.770229+00:00
-- url     : https://prove2.me/submissions/69319ef6-27a7-47d0-82f2-1f45061405cb

import Mathlib

set_option autoImplicit false


theorem solution (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) (hk : 0 < k)
    (hroot : (a / b) ^ k = 1) (h : (Fin 2 → Bool) → ℂ)
    (hh : ∀ x, h x = if x 0 = x 1 then 0 else if x 0 then b else a) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x / c = (starRingEnd ℂ) (h (fun i => !x i) / c) := by
  -- |a| = |b|
  have hnorm : ‖a / b‖ = 1 := by
    have h1 : ‖a / b‖ ^ k = 1 := by rw [← norm_pow, hroot, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 h1
  have hsq : Complex.normSq a = Complex.normSq b := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hb)] at hnorm
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]
  have hcb : (starRingEnd ℂ) b ≠ 0 := (map_ne_zero _).2 hb
  set ρ := a / (starRingEnd ℂ) b with hρ
  have hρρ : ρ * (starRingEnd ℂ) ρ = 1 := by
    rw [hρ, map_div₀, Complex.conj_conj]
    rw [div_mul_div_comm, mul_comm ((starRingEnd ℂ) b) b, Complex.mul_conj, Complex.mul_conj, hsq]
    have : (Complex.normSq b : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hb).ne'
    exact div_self this
  -- a scalar c with c = ρ * conj c
  obtain ⟨c, hc0, hcρ⟩ : ∃ c : ℂ, c ≠ 0 ∧ c = ρ * (starRingEnd ℂ) c := by
    by_cases hm : ρ = -1
    · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
      rw [hm, Complex.conj_I]; ring
    · refine ⟨1 + ρ, fun h0 => hm (by linear_combination h0), ?_⟩
      rw [map_add, map_one]
      linear_combination -hρρ
  have hcc : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).2 hc0
  -- a * conj c = conj b * c
  have e1 : a * (starRingEnd ℂ) c = (starRingEnd ℂ) b * c := by
    have hb' : (starRingEnd ℂ) b * ρ = a := by rw [hρ]; field_simp
    linear_combination (-(starRingEnd ℂ) b) * hcρ - (starRingEnd ℂ) c * hb'
  have e2 : b * (starRingEnd ℂ) c = (starRingEnd ℂ) a * c := by
    have := congrArg (starRingEnd ℂ) e1
    simp only [map_mul, Complex.conj_conj] at this
    linear_combination -this
  refine ⟨c, hc0, fun x => ?_⟩
  rw [hh, hh, map_div₀]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] <;>
    first
    | (rw [div_eq_div_iff hc0 hcc]; linear_combination e1)
    | (rw [div_eq_div_iff hc0 hcc]; linear_combination e2)

