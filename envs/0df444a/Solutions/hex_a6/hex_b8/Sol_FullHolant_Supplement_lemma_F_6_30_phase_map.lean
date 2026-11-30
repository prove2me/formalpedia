-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_30_phase_map
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:39.103773+00:00
-- url     : https://prove2.me/submissions/8e3f87a5-92a4-4f93-82b6-77a8d15de741

import Mathlib

set_option autoImplicit false

namespace FullHolantF630

theorem ne_zero_of_root {N : ℕ} (hN : N ≠ 0) {z : ℂ} (hz : z ^ N = 1) : z ≠ 0 := by
  rintro rfl; rw [zero_pow hN] at hz; exact zero_ne_one hz

theorem part1 (N : ℕ) (hN : 3 ≤ N) (R u v w : ℂ) (hR : R ^ N = 1) (hu : u ^ N = 1)
    (hv : v ^ N = 1) (hw : w ^ N = 1) :
    ((∃ r : Fin 4 → ℂ, (∀ i, r i ^ N = 1) ∧ r 0 * r 1 * r 2 * r 3 = R ∧
          r 0 * r 1 = u ∧ r 0 * r 2 = v ∧ r 0 * r 3 = w) ↔
        ∃ z : ℂ, z ^ N = 1 ∧ u * v * w / R = z ^ 2) := by
  have hN0 : N ≠ 0 := by omega
  have hR0 := ne_zero_of_root hN0 hR
  constructor
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    refine ⟨r 0, hr 0, ?_⟩
    have := ne_zero_of_root hN0 (hr 1); have := ne_zero_of_root hN0 (hr 2)
    have := ne_zero_of_root hN0 (hr 3)
    rw [← h1, ← h2, ← h3, ← h4]
    field_simp
  · rintro ⟨z, hz, hm⟩
    have hz0 := ne_zero_of_root hN0 hz
    refine ⟨![z, u / z, v / z, w / z], fun i => ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [div_pow, hz, hu, hv, hw]
    · change z * (u / z) * (v / z) * (w / z) = R
      have : u * v * w = R * z ^ 2 := by rw [← hm]; field_simp
      field_simp
      linear_combination this
    · change z * (u / z) = u; field_simp
    · change z * (v / z) = v; field_simp
    · change z * (w / z) = w; field_simp

theorem sq_inj_odd (N : ℕ) (hodd : Odd N) {a b : ℂ} (ha : a ^ N = 1) (hb : b ^ N = 1)
    (h : a ^ 2 = b ^ 2) : a = b := by
  obtain ⟨k, hk⟩ := hodd
  have hb0 : b ≠ 0 := ne_zero_of_root (by omega) hb
  set t := a / b
  have ht2 : t ^ 2 = 1 := by simp only [t, div_pow, h]; field_simp
  have htN : t ^ N = 1 := by simp only [t, div_pow, ha, hb]; simp
  have : t = 1 := by
    rw [hk, pow_succ, pow_mul, ht2, one_pow, one_mul] at htN; exact htN
  simp only [t] at this
  field_simp at this
  exact this

end FullHolantF630

open FullHolantF630 in
theorem solution (N : ℕ) (hN : 3 ≤ N) :
    (∀ R u v w : ℂ, R ^ N = 1 → u ^ N = 1 → v ^ N = 1 → w ^ N = 1 →
      ((∃ r : Fin 4 → ℂ, (∀ i, r i ^ N = 1) ∧ r 0 * r 1 * r 2 * r 3 = R ∧
          r 0 * r 1 = u ∧ r 0 * r 2 = v ∧ r 0 * r 3 = w) ↔
        ∃ z : ℂ, z ^ N = 1 ∧ u * v * w / R = z ^ 2)) ∧
    (Odd N →
      (∀ r r' : Fin 4 → ℂ, (∀ i, r i ^ N = 1) → (∀ i, r' i ^ N = 1) →
        r 0 * r 1 * r 2 * r 3 = r' 0 * r' 1 * r' 2 * r' 3 → r 0 * r 1 = r' 0 * r' 1 →
        r 0 * r 2 = r' 0 * r' 2 → r 0 * r 3 = r' 0 * r' 3 → r = r') ∧
      (∀ R u v w : ℂ, R ^ N = 1 → u ^ N = 1 → v ^ N = 1 → w ^ N = 1 →
        ∃ r : Fin 4 → ℂ, (∀ i, r i ^ N = 1) ∧ r 0 * r 1 * r 2 * r 3 = R ∧
          r 0 * r 1 = u ∧ r 0 * r 2 = v ∧ r 0 * r 3 = w)) := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨part1 N hN, fun hodd => ⟨?_, ?_⟩⟩
  · intro r r' hr hr' h1 h2 h3 h4
    have nz : ∀ i, r i ≠ 0 := fun i => ne_zero_of_root hN0 (hr i)
    have nz' : ∀ i, r' i ≠ 0 := fun i => ne_zero_of_root hN0 (hr' i)
    have hsq : r 0 ^ 2 = r' 0 ^ 2 := by
      have e : r 0 ^ 2 = (r 0 * r 1) * (r 0 * r 2) * (r 0 * r 3) / (r 0 * r 1 * r 2 * r 3) := by
        have := nz 1; have := nz 2; have := nz 3; have := nz 0; field_simp
      have e' : r' 0 ^ 2 = (r' 0 * r' 1) * (r' 0 * r' 2) * (r' 0 * r' 3) /
          (r' 0 * r' 1 * r' 2 * r' 3) := by
        have := nz' 1; have := nz' 2; have := nz' 3; have := nz' 0; field_simp
      rw [e, e', h1, h2, h3, h4]
    have h0 := sq_inj_odd N hodd (hr 0) (hr' 0) hsq
    have hc : ∀ i, r 0 * r i = r' 0 * r' i → r i = r' i := by
      intro i hi; rw [h0] at hi; exact mul_left_cancel₀ (nz' 0) hi
    funext i
    fin_cases i
    · exact h0
    · exact hc 1 h2
    · exact hc 2 h3
    · exact hc 3 h4
  · intro R u v w hR hu hv hw
    obtain ⟨k, hk⟩ := hodd
    have hR0 := ne_zero_of_root hN0 hR
    set m := u * v * w / R
    have hm : m ^ N = 1 := by simp only [m, div_pow, mul_pow, hu, hv, hw, hR]; simp
    refine (part1 N hN R u v w hR hu hv hw).2 ⟨m ^ (k + 1), ?_, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul, hm, one_pow]
    · rw [← pow_mul, show (k + 1) * 2 = N + 1 by omega, pow_succ, hm, one_mul]
