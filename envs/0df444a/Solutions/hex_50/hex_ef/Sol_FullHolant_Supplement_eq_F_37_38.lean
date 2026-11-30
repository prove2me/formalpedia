-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_37_38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:27:46.13997+00:00
-- url     : https://prove2.me/submissions/cd2ad580-9de8-40be-83a9-4d0397cba950

import Mathlib
import Definitions.hex_71.hex_d5.Def_FullHolant_KMatrix

set_option autoImplicit false

open FullHolant

open FullHolant

theorem solution (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z).transpose * matX =
        Matrix.diagonal (fun i : Bool => if i then z else (starRingEnd ℂ) z) ∧
    (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z).transpose * matX *
        (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z) =
      ((Complex.normSq z : ℝ) : ℂ) • matX ∧
    ((∃ c : ℂ, c ≠ 0 ∧
        (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z).transpose * matX *
          (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) w else w) = c • matX) ↔
      ∃ r : ℝ, r ≠ 0 ∧ w = r * z) ∧
    ((∃ r : ℝ, r ≠ 0 ∧ w = r * z) ↔
      ∃ c : ℂ, c ≠ 0 ∧
        (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) w else w) =
          c • (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z)) := by
  have hM : ∀ a b : ℂ,
      (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) a else a).transpose * matX *
          (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) b else b) =
        Matrix.of fun i j : Bool => if i = j then 0 else if i then a * (starRingEnd ℂ) b else (starRingEnd ℂ) a * b := by
    intro a b
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, matX]
  have hcz : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, matX]
  · rw [hM]
    ext i j
    cases i <;> cases j <;> simp [matX, Complex.mul_conj, Complex.normSq_eq_conj_mul_self]
  · rw [hM]
    constructor
    · rintro ⟨c, hc, h⟩
      have h1 := congrFun (congrFun h false) true
      have h2 := congrFun (congrFun h true) false
      simp [matX] at h1 h2
      -- (starRingEnd ℂ) z * w = c = z * (starRingEnd ℂ) w, so (starRingEnd ℂ) z * w is real
      have hreal : (starRingEnd ℂ) ((starRingEnd ℂ) z * w) = (starRingEnd ℂ) z * w := by
        rw [map_mul, Complex.conj_conj, h1, ← h2]
      obtain ⟨t, ht⟩ : ∃ t : ℝ, (starRingEnd ℂ) z * w = t := ⟨((starRingEnd ℂ) z * w).re,
        (Complex.conj_eq_iff_re.1 hreal).symm⟩
      have hn : (Complex.normSq z : ℂ) ≠ 0 := by
        exact_mod_cast (Complex.normSq_pos.2 hz).ne'
      refine ⟨t / Complex.normSq z, ?_, ?_⟩
      · have : t ≠ 0 := by
          intro h0; rw [h0] at ht; simp at ht
          rcases ht with h | h <;> contradiction
        exact div_ne_zero this (Complex.normSq_pos.2 hz).ne'
      · push_cast
        rw [← ht]
        field_simp
        rw [Complex.normSq_eq_conj_mul_self]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(r : ℂ) * (Complex.normSq z : ℂ), ?_, ?_⟩
      · exact mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast (Complex.normSq_pos.2 hz).ne')
      · ext i j
        cases i <;> cases j <;> simp [matX, Complex.normSq_eq_conj_mul_self] <;> ring
  · constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, by exact_mod_cast hr, ?_⟩
      ext i j
      cases i <;> cases j <;> simp
    · rintro ⟨c, hc, h⟩
      have h1 := congrFun (congrFun h false) true
      have h2 := congrFun (congrFun h true) false
      simp at h1 h2
      -- w = c z, (starRingEnd ℂ) w = c (starRingEnd ℂ) z
      have hcc : (starRingEnd ℂ) c = c := by
        have : (starRingEnd ℂ) w = (starRingEnd ℂ) c * (starRingEnd ℂ) z := by rw [h1, map_mul]
        rw [h2] at this
        exact (mul_right_cancel₀ hcz this).symm
      refine ⟨c.re, ?_, ?_⟩
      · intro h0
        have : c = 0 := by
          rw [← Complex.conj_eq_iff_re.1 hcc, h0]; simp
        exact hc this
      · rw [Complex.conj_eq_iff_re.1 hcc, h1]

