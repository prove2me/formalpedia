-- Prove2me | solution 1 for MindUpload.Refit.holdoutEnvelopeForNearOptimalCalibration
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:27:02.489052+00:00
-- url     : https://prove2.me/submissions/d2139e08-405e-45b8-81a6-b6e411f0c343

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

def loss {I : Type*} (s : Finset I) (e d : I → ℝ) (t : ℝ) :=
  ∑ i ∈ s, (e i + d i * t)^2

theorem solution
    {I J : Type*} (train : Finset I) (test : Finset J)
    (e d : I → ℝ) (f g : J → ℝ)
    (htr : 0 < ∑ i ∈ train, (d i)^2)
    (hte : 0 < ∑ j ∈ test, (g j)^2)
    (r : ℝ) (hr : 0 ≤ r) :
    let A := ∑ i ∈ train, (d i)^2
    let t₀ := -(∑ i ∈ train, e i * d i) / A
    let v := -(∑ j ∈ test, f j * g j) / (∑ j ∈ test, (g j)^2)
    let l := t₀ - r
    let h := t₀ + r
    let p := max l (min h v)
    let lo := loss test f g p
    let hi := max (loss test f g l) (loss test f g h)
    (∀ t, loss train e d t ≤ loss train e d t₀ + A * r^2 →
      lo ≤ loss test f g t ∧ loss test f g t ≤ hi) ∧
    (∃ t, loss train e d t ≤ loss train e d t₀ + A * r^2 ∧ loss test f g t = lo) ∧
    (∃ t, loss train e d t ≤ loss train e d t₀ + A * r^2 ∧ loss test f g t = hi) := by
  have key :
      (∀ t, loss train e d t
          ≤ loss train e d (-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2))
            + (∑ i ∈ train, (d i)^2) * r^2 →
        loss test f g (max ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) - r)
            (min ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) + r)
              (-(∑ j ∈ test, f j * g j) / (∑ j ∈ test, (g j)^2))))
          ≤ loss test f g t ∧
        loss test f g t
          ≤ max (loss test f g ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) - r))
              (loss test f g ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) + r))) ∧
      (∃ t, loss train e d t
          ≤ loss train e d (-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2))
            + (∑ i ∈ train, (d i)^2) * r^2 ∧
        loss test f g t
          = loss test f g (max ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) - r)
              (min ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) + r)
                (-(∑ j ∈ test, f j * g j) / (∑ j ∈ test, (g j)^2))))) ∧
      (∃ t, loss train e d t
          ≤ loss train e d (-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2))
            + (∑ i ∈ train, (d i)^2) * r^2 ∧
        loss test f g t
          = max (loss test f g ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) - r))
              (loss test f g ((-(∑ i ∈ train, e i * d i) / (∑ i ∈ train, (d i)^2)) + r))) := by
    set A : ℝ := ∑ i ∈ train, (d i)^2 with hAdef
    set B : ℝ := ∑ i ∈ train, e i * d i with hBdef
    set C : ℝ := ∑ i ∈ train, (e i)^2 with hCdef
    set D : ℝ := ∑ j ∈ test, (g j)^2 with hDdef
    set E : ℝ := ∑ j ∈ test, f j * g j with hEdef
    set F : ℝ := ∑ j ∈ test, (f j)^2 with hFdef
    set t₀ : ℝ := -B / A with ht₀def
    set v : ℝ := -E / D with hvdef
    set l : ℝ := t₀ - r with hldef
    set uu : ℝ := t₀ + r with hudef
    set p : ℝ := max l (min uu v) with hpdef
    have hApos : 0 < A := htr
    have hDpos : 0 < D := hte
    have hAne : A ≠ 0 := ne_of_gt hApos
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hexpL : ∀ t : ℝ, loss train e d t = A * t^2 + 2 * B * t + C := by
      intro t
      show (∑ i ∈ train, (e i + d i * t)^2) = A * t^2 + 2 * B * t + C
      have hsum : (∑ i ∈ train, (e i + d i * t)^2)
          = ∑ i ∈ train, ((d i)^2 * t^2 + 2 * (e i * d i) * t + (e i)^2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsum]
      simp [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, hAdef, hBdef, hCdef]
    have hexpH : ∀ t : ℝ, loss test f g t = D * t^2 + 2 * E * t + F := by
      intro t
      show (∑ j ∈ test, (f j + g j * t)^2) = D * t^2 + 2 * E * t + F
      have hsum : (∑ j ∈ test, (f j + g j * t)^2)
          = ∑ j ∈ test, ((g j)^2 * t^2 + 2 * (f j * g j) * t + (f j)^2) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsum]
      simp [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, hDdef, hEdef, hFdef]
    have hsquareL : ∀ t : ℝ, loss train e d t = loss train e d t₀ + A * (t - t₀)^2 := by
      intro t
      rw [hexpL t, hexpL t₀, ht₀def]
      field_simp
      ring
    have hsquareH : ∀ t : ℝ, loss test f g t = loss test f g v + D * (t - v)^2 := by
      intro t
      rw [hexpH t, hexpH v, hvdef]
      field_simp
      ring
    have hl_le_uu : l ≤ uu := by rw [hldef, hudef]; linarith
    have hcond : ∀ t : ℝ, (loss train e d t ≤ loss train e d t₀ + A * r^2) ↔ (l ≤ t ∧ t ≤ uu) := by
      intro t
      rw [hsquareL t, hldef, hudef]
      constructor
      · intro ht
        have hsq : (t - t₀)^2 ≤ r^2 := by
          have h2 : A * (t - t₀)^2 ≤ A * r^2 := by linarith [ht]
          exact (mul_le_mul_iff_of_pos_left hApos).mp h2
        have habs : |t - t₀| ≤ r := abs_le_of_sq_le_sq hsq hr
        rw [abs_le] at habs
        constructor <;> linarith
      · intro ht
        have habs : |t - t₀| ≤ r := by
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
        have hsq : (t - t₀)^2 ≤ r^2 := by
          have h := pow_le_pow_left₀ (abs_nonneg (t - t₀)) habs 2
          simpa [sq_abs] using h
        have hm := mul_le_mul_of_nonneg_left hsq hApos.le
        linarith
    have hp_mem : l ≤ p ∧ p ≤ uu := by
      rw [hpdef]
      constructor
      · exact le_max_left _ _
      · exact max_le (by rw [hldef, hudef] at *; linarith) (min_le_left _ _)
    have hdist_lo : ∀ t : ℝ, l ≤ t → t ≤ uu → (p - v)^2 ≤ (t - v)^2 := by
      intro t ht1 ht2
      rcases le_total v l with hvl | hvl
      · have hp_eq : p = l := by
          rw [hpdef, min_eq_right (hvl.trans hl_le_uu), max_eq_left hvl]
        rw [hp_eq]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · rcases le_total uu v with huv | huv
        · have hp_eq : p = uu := by
            rw [hpdef, min_eq_left huv, max_eq_right hl_le_uu]
          rw [hp_eq]
          have e1 : (uu - v)^2 = (v - uu)^2 := by ring
          have e2 : (t - v)^2 = (v - t)^2 := by ring
          rw [e1, e2]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        · have hp_eq : p = v := by
            rw [hpdef, min_eq_right huv, max_eq_right hvl]
          rw [hp_eq]
          have h0 : (0:ℝ) ≤ (t - v)^2 := sq_nonneg _
          simpa using h0
    have hdist_hi : ∀ t : ℝ, l ≤ t → t ≤ uu → (t - v)^2 ≤ max ((l - v)^2) ((uu - v)^2) := by
      intro t ht1 ht2
      rcases le_total t v with htv | htv
      · apply le_trans _ (le_max_left _ _)
        have e1 : (t - v)^2 = (v - t)^2 := by ring
        have e2 : (l - v)^2 = (v - l)^2 := by ring
        rw [e1, e2]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · apply le_trans _ (le_max_right _ _)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have ht' := (hcond t).mp ht
      constructor
      · calc loss test f g p = loss test f g v + D * (p - v)^2 := hsquareH p
          _ ≤ loss test f g v + D * (t - v)^2 := by
            have hm := mul_le_mul_of_nonneg_left (hdist_lo t ht'.1 ht'.2) hDpos.le
            linarith
          _ = loss test f g t := (hsquareH t).symm
      · rcases le_total ((l - v)^2) ((uu - v)^2) with hc | hc
        · have hmaxH : max (loss test f g l) (loss test f g uu) = loss test f g uu := by
            rw [hsquareH l, hsquareH uu]
            apply max_eq_right
            have hm := mul_le_mul_of_nonneg_left hc hDpos.le
            linarith
          rw [hmaxH, hsquareH t, hsquareH uu]
          have hd := hdist_hi t ht'.1 ht'.2
          rw [max_eq_right hc] at hd
          have hm := mul_le_mul_of_nonneg_left hd hDpos.le
          linarith
        · have hmaxH : max (loss test f g l) (loss test f g uu) = loss test f g l := by
            rw [hsquareH l, hsquareH uu]
            apply max_eq_left
            have hm := mul_le_mul_of_nonneg_left hc hDpos.le
            linarith
          rw [hmaxH, hsquareH t, hsquareH l]
          have hd := hdist_hi t ht'.1 ht'.2
          rw [max_eq_left hc] at hd
          have hm := mul_le_mul_of_nonneg_left hd hDpos.le
          linarith
    · exact ⟨p, (hcond p).mpr hp_mem, rfl⟩
    · rcases le_total (loss test f g l) (loss test f g uu) with hc | hc
      · exact ⟨uu, (hcond uu).mpr ⟨hl_le_uu, le_refl uu⟩, by rw [max_eq_right hc]⟩
      · exact ⟨l, (hcond l).mpr ⟨le_refl l, hl_le_uu⟩, by rw [max_eq_left hc]⟩
  exact key
