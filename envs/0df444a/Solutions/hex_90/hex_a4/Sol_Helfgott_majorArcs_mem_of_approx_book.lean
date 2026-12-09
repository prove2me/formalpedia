-- Prove2me | solution 1 for Helfgott.majorArcs_mem_of_approx_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T02:32:55.634262+00:00
-- url     : https://prove2.me/submissions/a0eaa66c-7017-4c13-9b06-55225a3d94e0

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open Real
open scoped BigOperators Classical
set_option maxHeartbeats 4000000

open Helfgott

lemma p2m_reduce_frac {n₀ : ℤ} {N : ℕ} (hN : 0 < N) (hcop : IsCoprime n₀ (N : ℤ)) :
    ∃ a' : ℕ, a' < N ∧ Nat.Coprime a' N ∧
      ((a' : ℝ) / (N : ℝ) : AddCircle (1 : ℝ)) = ((n₀ : ℝ) / (N : ℝ) : AddCircle (1 : ℝ)) := by
  have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set r₀ : ℤ := n₀ % (N : ℤ) with hr₀
  have hr0 : 0 ≤ r₀ := Int.emod_nonneg _ hNz.ne'
  have hrlt : r₀ < (N : ℤ) := Int.emod_lt_of_pos _ hNz
  have hdec : (N : ℤ) * (n₀ / (N : ℤ)) + r₀ = n₀ := by
    simpa [hr₀] using Int.mul_ediv_add_emod n₀ (N : ℤ)
  have hcast : ((r₀.toNat : ℕ) : ℤ) = r₀ := Int.toNat_of_nonneg hr0
  have hcopr : IsCoprime r₀ (N : ℤ) := by
    obtain ⟨x, y, hxy⟩ := hcop
    refine ⟨x, x * (n₀ / (N : ℤ)) + y, ?_⟩
    have h : x * ((N : ℤ) * (n₀ / (N : ℤ)) + r₀) + y * (N : ℤ) = 1 := by
      rw [hdec]; exact hxy
    linear_combination h
  refine ⟨r₀.toNat, by omega, ?_, ?_⟩
  · rw [← Nat.isCoprime_iff_coprime, hcast]; exact hcopr
  · have hcastR : ((r₀.toNat : ℕ) : ℝ) = (r₀ : ℝ) := by exact_mod_cast hcast
    have hsplit : (n₀ : ℝ) = (N : ℝ) * ((n₀ / (N : ℤ) : ℤ) : ℝ) + (r₀ : ℝ) := by
      exact_mod_cast hdec.symm
    have hz : (n₀ : ℝ) / (N : ℝ) - (r₀ : ℝ) / (N : ℝ) = ((n₀ / (N : ℤ) : ℤ) : ℝ) := by
      rw [← sub_div, div_eq_iff (ne_of_gt hNpos)]
      linarith [hsplit]
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(n₀ / (N : ℤ)), ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    rw [hcastR]
    linarith [hz]

lemma p2m_odd_of_coprime_even {a : ℤ} {q : ℕ} (hcop : IsCoprime a (q : ℤ)) (hq : Even q) : Odd a := by
  rw [← Int.not_even_iff_odd]
  intro ha
  obtain ⟨c, hc⟩ := ha
  obtain ⟨j, hj⟩ := hq
  obtain ⟨u, v, huv⟩ := hcop
  have hq' : (q : ℤ) = 2 * (j : ℤ) := by rw [hj]; push_cast; ring
  have hmain : 2 * (u * c + v * (j : ℤ)) = 1 := by
    have h1 : u * a + v * (q : ℤ) = 1 := huv
    rw [hc, hq'] at h1
    linear_combination h1
  omega

theorem solution (α : AddCircle (1 : ℝ)) (y δ δ₀ : ℝ) (r : ℕ) (a : ℤ) (q : ℕ)
    (hy : 0 < y) (hδ₀ : 0 ≤ δ₀) (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / y : ℝ) : AddCircle (1 : ℝ)))
    (hqr : (q : ℝ) ≤ (r : ℝ)) (hδq : |δ| * (q : ℝ) < δ₀ * (r : ℝ)) :
    α ∈ majorArcs δ₀ r y := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ((t : ℝ) : AddCircle (1 : ℝ)) = α := by
    simpa using QuotientAddGroup.mk_surjective α
  subst ht
  have hnc : ∀ x : ℝ, ‖(x : AddCircle (1 : ℝ))‖ ≤ |x| := by
    intro x
    rw [AddCircle.norm_eq]
    simpa using round_le x 0
  have hsum : ((t + t : ℝ) : AddCircle (1 : ℝ)) = (((a : ℝ) / (q : ℝ) + δ / y : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add]
    exact happrox
  have hmem : (t + t - ((a : ℝ) / (q : ℝ) + δ / y)) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hsum
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hk' : (k : ℝ) = t + t - ((a : ℝ) / (q : ℝ) + δ / y) := by
    simpa using hk
  set m : ℤ := a + k * (q : ℤ) with hm
  have hcastm : (m : ℝ) = (a : ℝ) + (k : ℝ) * (q : ℝ) := by
    first
    | (rw [hm]; push_cast; ring)
    | (push_cast [hm]; ring)
  have h2t : t + t = (m : ℝ) / (q : ℝ) + δ / y := by
    have hk2 : t + t = ((a : ℝ) / (q : ℝ) + δ / y) + (k : ℝ) := by linarith [hk']
    have hkq : ((k : ℝ) * (q : ℝ)) / (q : ℝ) = (k : ℝ) := mul_div_cancel_right₀ _ hqne
    have hadd : ((a : ℝ) + (k : ℝ) * (q : ℝ)) / (q : ℝ) = (a : ℝ) / (q : ℝ) + (k : ℝ) := by
      rw [add_div, hkq]
    have hstep : ((a : ℝ) / (q : ℝ) + δ / y) + (k : ℝ) = (m : ℝ) / (q : ℝ) + δ / y := by
      rw [hcastm, hadd]
      ring
    linarith [hk2, hstep]
  have hdif : t - (m : ℝ) / (2 * (q : ℝ)) = δ / (2 * y) := by
    first
    | linear_combination (1 / 2) * h2t
    | (have hkey : (t + t) * ((q : ℝ) * y) = ((m : ℝ) / (q : ℝ) + δ / y) * ((q : ℝ) * y) := by rw [h2t]
       field_simp at hkey ⊢
       linarith [hkey])
  have hdist : dist ((t : ℝ) : AddCircle (1 : ℝ)) (((m : ℝ) / (2 * (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))
      ≤ |δ / (2 * y)| := by
    have hsub : ((t : ℝ) : AddCircle (1 : ℝ)) - (((m : ℝ) / (2 * (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))
        = ((δ / (2 * y) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_sub, hdif]
    rw [dist_eq_norm, hsub]
    exact hnc _
  have hrad : |δ / (2 * y)| < δ₀ * (r : ℝ) / (2 * (q : ℝ) * y) := by
    have h1 : |δ| * (q : ℝ) / (2 * (q : ℝ) * y) = |δ| / (2 * y) := by field_simp
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * y by positivity), ← h1]
    exact div_lt_div_of_pos_right hδq (by positivity)
  have hcopm : IsCoprime m (q : ℤ) := by
    have h := hcop.add_mul_right_left k
    simpa [hm] using h
  by_cases hpar : Odd q ∧ Even m
  · obtain ⟨hqo, b, hb0⟩ := hpar
    have hb : m = 2 * b := by linarith [hb0]
    have hcop2b : IsCoprime (2 * b) (q : ℤ) := by rw [← hb]; exact hcopm
    have hcopb : IsCoprime b (q : ℤ) := by
      obtain ⟨x, y', hxy⟩ := hcop2b
      refine ⟨2 * x, y', ?_⟩
      linear_combination hxy
    obtain ⟨b', hb'lt, hb'cop, hb'eq⟩ := p2m_reduce_frac (n₀ := b) (N := q) hq1 hcopb
    have hbq : ((b : ℝ) / (q : ℝ) : ℝ) = (m : ℝ) / (2 * (q : ℝ)) := by
      rw [hb]
      push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hdistB : dist ((t : ℝ) : AddCircle (1 : ℝ)) (((b' : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))
        ≤ |δ / (2 * y)| := by
      rw [hb'eq, hbq]
      exact hdist
    have hqr' : q ≤ r := by exact_mod_cast hqr
    refine ⟨q, b', hq1, hb'lt, hb'cop, Or.inl ⟨hqo, hqr', ?_⟩⟩
    exact lt_of_le_of_lt hdistB hrad
  · have hmo : Odd m := by
      rcases Nat.even_or_odd q with hqe | hqo
      · have hao : Odd a := p2m_odd_of_coprime_even hcop hqe
        obtain ⟨j, hj0⟩ := hqe
        have hj : q = 2 * j := by linarith
        have hqev : Even (q : ℤ) := ⟨(j : ℤ), by push_cast [hj]; ring⟩
        have hkev : Even (k * (q : ℤ)) := hqev.mul_left k
        have hodd : Odd (a + k * (q : ℤ)) := hao.add_even hkev
        rw [hm]
        exact hodd
      · have hne : ¬ Even m := fun h => hpar ⟨hqo, h⟩
        exact Int.not_even_iff_odd.mp hne
    have hm2 : IsCoprime m (2 : ℤ) := Int.isCoprime_two_right.mpr hmo
    have hcopN : IsCoprime m (((2 * q : ℕ) : ℤ)) := by
      push_cast
      simpa [mul_comm] using hcopm.mul_right hm2
    have h2q : 0 < 2 * q := by omega
    obtain ⟨a', ha'lt, ha'cop, ha'eq⟩ := p2m_reduce_frac (n₀ := m) (N := 2 * q) h2q hcopN
    have hcast2q : (((2 * q : ℕ) : ℝ)) = 2 * (q : ℝ) := by push_cast; ring
    rw [hcast2q] at ha'eq
    have hdistA : dist ((t : ℝ) : AddCircle (1 : ℝ)) (((a' : ℝ) / (2 * (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))
        ≤ |δ / (2 * y)| := by
      rw [ha'eq]
      exact hdist
    have hqr2 : 2 * q ≤ 2 * r := Nat.mul_le_mul_left 2 (by exact_mod_cast hqr : q ≤ r)
    have hgoal : dist ((t : ℝ) : AddCircle (1 : ℝ)) (((a' : ℝ) / (((2 * q : ℕ) : ℝ)) : ℝ) : AddCircle (1 : ℝ))
        < δ₀ * (r : ℝ) / (((2 * q : ℕ) : ℝ) * y) := by
      have hrad2 : |δ / (2 * y)| < δ₀ * (r : ℝ) / (((2 * q : ℕ) : ℝ) * y) := by
        rw [hcast2q]
        exact hrad
      have harg : (((a' : ℝ) / (((2 * q : ℕ) : ℝ)) : ℝ) : AddCircle (1 : ℝ))
          = (((a' : ℝ) / (2 * (q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [hcast2q]
      rw [harg]
      exact lt_of_le_of_lt hdistA hrad2
    exact ⟨2 * q, a', h2q, ha'lt, ha'cop, Or.inr ⟨⟨q, by ring⟩, hqr2, hgoal⟩⟩
