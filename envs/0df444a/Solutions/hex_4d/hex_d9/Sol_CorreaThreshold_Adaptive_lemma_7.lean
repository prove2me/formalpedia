-- Prove2me | solution 1 for CorreaThreshold.Adaptive.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T14:55:43.037498+00:00
-- url     : https://prove2.me/submissions/10418073-761d-4470-8585-39bbd5c671f1

import Mathlib
import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting

open CorreaThreshold.Adaptive MeasureTheory ProbabilityTheory

/-- `G(v) = v (log v - 1)` is antitone on `(0, 1]`. -/
private lemma l7_G_anti {Y u : ℝ} (hY : 0 < Y) (hYu : Y ≤ u) (hu : u ≤ 1) :
    u * (Real.log u - 1) ≤ Y * (Real.log Y - 1) := by
  have hu0 : 0 < u := lt_of_lt_of_le hY hYu
  have h1 : Real.log (u / Y) ≤ u / Y - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hY)
  rw [Real.log_div hu0.ne' hY.ne'] at h1
  have h2 : Y * (Real.log u - Real.log Y) ≤ u - Y := by
    have := mul_le_mul_of_nonneg_left h1 hY.le
    have e : Y * (u / Y - 1) = u - Y := by field_simp
    linarith
  have h3 : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu
  have h4 : (u - Y) * Real.log u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h3
  nlinarith

/-- Comparison of the ODE solution with the explicit subsolution
`τ ↦ (1-τ) exp(L/(1-τ)) - (β-1) τ - ε τ`. -/
private lemma l7_cmp (β : ℝ) (hβ : 1 < β) (y : ℝ → ℝ) (hy : IsODESol β y 1)
    (s h : ℝ) (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h < 1) (hsh : s + h ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    (1 - h) * Real.exp (Real.log (y s) / (1 - h)) - (β - 1) * h - ε * h ≤ y (s + h) := by
  obtain ⟨hcont, _, hder, hpos⟩ := hy
  set L := Real.log (y s) with hL
  have hys : 0 < y s ∧ y s ≤ 1 := hpos s ⟨hs, by linarith⟩
  have hL0 : L ≤ 0 := Real.log_nonpos hys.1.le hys.2
  let f : ℝ → ℝ := fun t =>
    (1 - (t - s)) * Real.exp (L / (1 - (t - s))) - (β - 1) * (t - s) - ε * (t - s)
  let f' : ℝ → ℝ := fun t =>
    Real.exp (L / (1 - (t - s))) * (L / (1 - (t - s)) - 1) - (β - 1) - ε
  have hfd : ∀ t, t - s < 1 → HasDerivAt f (f' t) t := by
    intro t ht
    have hne : (1 - (t - s)) ≠ 0 := by linarith
    have hlin : HasDerivAt (fun t : ℝ => 1 - (t - s)) (-1) t := by
      have := ((hasDerivAt_id t).sub_const s).const_sub 1
      simpa using this
    have hdiv : HasDerivAt (fun t : ℝ => L / (1 - (t - s))) (L / (1 - (t - s)) ^ 2) t := by
      have := (hasDerivAt_const t L).div hlin hne
      exact this.congr_deriv (by ring)
    have hexp := hdiv.exp
    have hprod := hlin.mul hexp
    have hlin2 : HasDerivAt (fun t : ℝ => t - s) 1 t := (hasDerivAt_id t).sub_const s
    have hall := (hprod.sub (hlin2.const_mul (β - 1))).sub (hlin2.const_mul ε)
    have hall' : HasDerivAt f (-1 * Real.exp (L / (1 - (t - s))) + (1 - (t - s)) *
        (Real.exp (L / (1 - (t - s))) * (L / (1 - (t - s)) ^ 2)) - (β - 1) * 1 - ε * 1) t := hall
    refine hall'.congr_deriv ?_
    show _ = Real.exp (L / (1 - (t - s))) * (L / (1 - (t - s)) - 1) - (β - 1) - ε
    field_simp
    ring
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f') (a := s) (b := s + h)
    (B := y) (B' := fun t => y t * (Real.log (y t) - 1) - (β - 1))
    (fun t ht => (hfd t (by linarith [ht.2])).continuousAt.continuousWithinAt)
    (fun t ht => (hfd t (by linarith [ht.2])).hasDerivWithinAt)
    (by simp [f, hL, Real.exp_log hys.1])
    (hcont.mono (Set.Icc_subset_Icc hs hsh))
    (fun t ht => hder t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (by
      intro t ht heq
      have hts : 0 ≤ t - s := by linarith [ht.1]
      have hts1 : t - s < 1 := by linarith [ht.2]
      have hpos' : 0 < 1 - (t - s) := by linarith
      have hyt := hpos t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      set u := Real.exp (L / (1 - (t - s))) with hu
      have hu0 : 0 < u := Real.exp_pos _
      have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hL0 hpos'.le)
      have hlogu : Real.log u = L / (1 - (t - s)) := Real.log_exp _
      have hYu : y t ≤ u := by
        rw [← heq]
        simp only [f]
        nlinarith
      have hG := l7_G_anti hyt.1 hYu hu1
      rw [hlogu] at hG
      simp only [f']
      linarith)
  have := key (x := s + h) ⟨by linarith, le_refl _⟩
  simp only [f, add_sub_cancel_left] at this
  linarith

/-- The one-step lower bound for the ODE solution. -/
private lemma l7_step (β : ℝ) (hβ : 1 < β) (y : ℝ → ℝ) (hy : IsODESol β y 1)
    (s h : ℝ) (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h < 1) (hsh : s + h ≤ 1) :
    (1 - h) * Real.exp (Real.log (y s) / (1 - h)) - (β - 1) * h ≤ y (s + h) := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  have := l7_cmp β hβ y hy s h hs hh hh1 hsh (δ / (2 * h)) (by positivity)
  have e : δ / (2 * h) * h = δ / 2 := by field_simp
  rw [e] at this
  linarith

theorem solution {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (hβ : 5 / 4 < β) (y : ℝ → ℝ)
    (hy : IsODESol β y 1) (x₁ : ℝ) (hx₁ : 0 ≤ x₁) (hx₁β : x₁ ^ (n - 1) < 1 - β / n) :
    ∀ i ∈ Finset.Icc 1 n, wseq n x₁ i < y ((i : ℝ) / n) := by
  have hβ1 : 1 < β := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hh : (0 : ℝ) < 1 / n := by positivity
  have hh1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn0]; linarith
  -- the step in the form of the recursion
  have hstep : ∀ i : ℕ, i < n →
      ((n : ℝ) - 1) / n * (y ((i : ℝ) / n)) ^ ((n : ℝ) / ((n : ℝ) - 1)) - (β - 1) / n
        ≤ y (((i + 1 : ℕ) : ℝ) / n) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hs : 0 ≤ (i : ℝ) / n := by positivity
    have hsh : (i : ℝ) / n + 1 / n ≤ 1 := by
      rw [← add_div, div_le_one hn0]; linarith
    have := l7_step β hβ1 y hy _ _ hs hh hh1 hsh
    have hys : 0 < y ((i : ℝ) / n) := (hy.2.2.2 _ ⟨hs, by
      have : (i : ℝ) / n < 1 := by rw [div_lt_one hn0]; linarith
      exact this⟩).1
    rw [Real.rpow_def_of_pos hys]
    have e1 : ((i + 1 : ℕ) : ℝ) / n = (i : ℝ) / n + 1 / n := by push_cast; ring
    have e2 : Real.log (y ((i : ℝ) / n)) / (1 - 1 / n)
        = Real.log (y ((i : ℝ) / n)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
      field_simp
    have e3 : (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / n := by field_simp
    have e4 : (β - 1) * (1 / (n : ℝ)) = (β - 1) / n := by ring
    rw [e1]
    rw [e2, e3, e4] at this
    exact this
  intro i hi
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
  induction i, hi1 using Nat.le_induction with
  | base =>
    have := hstep 0 (by omega)
    simp only [Nat.cast_zero, zero_div, hy.2.1, Real.one_rpow, zero_add] at this
    have e : ((n : ℝ) - 1) / n * 1 - (β - 1) / n = 1 - β / n := by field_simp; ring
    rw [e] at this
    simp only [Nat.cast_one]
    show x₁ ^ (n - 1) < _
    norm_num at this ⊢
    linarith
  | succ m hm ih =>
    have ih' := ih (Finset.mem_Icc.mpr ⟨hm, by omega⟩) (by omega)
    have hs := hstep m (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hw : wseq n x₁ (k + 1 + 1) = ((n : ℝ) - 1) / n * (max (wseq n x₁ (k + 1)) 0) ^
        ((n : ℝ) / ((n : ℝ) - 1)) + x₁ ^ (n - 1) - ((n : ℝ) - 1) / n := rfl
    rw [hw]
    have hmn : ((k + 1 : ℕ) : ℝ) / n < 1 := by
      rw [div_lt_one hn0]; exact_mod_cast (show k + 1 < n by omega)
    have hys : 0 < y (((k + 1 : ℕ) : ℝ) / n) :=
      (hy.2.2.2 _ ⟨by positivity, hmn⟩).1
    have hmax : max (wseq n x₁ (k + 1)) 0 ≤ y (((k + 1 : ℕ) : ℝ) / n) :=
      max_le ih'.le hys.le
    have hpow := Real.rpow_le_rpow (le_max_right _ 0) hmax
      (z := (n : ℝ) / ((n : ℝ) - 1)) (by positivity)
    have hc : 0 ≤ ((n : ℝ) - 1) / n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hc
    have e : 1 - β / (n : ℝ) - ((n : ℝ) - 1) / n = -((β - 1) / n) := by field_simp; ring
    linarith
