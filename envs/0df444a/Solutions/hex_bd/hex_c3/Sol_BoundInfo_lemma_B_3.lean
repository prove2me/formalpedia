-- Prove2me | solution 1 for BoundInfo.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:29:27.779759+00:00
-- url     : https://prove2.me/submissions/106fa709-9faa-4772-84d4-fc8dcefbb967

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

open BoundInfo

namespace A4B3

open Real

/-- `η(x) + η(y) = (x+y) h(y/(x+y)) + η(x+y)` for `x, y ≥ 0`. -/
lemma negMulLog_split (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog x + negMulLog y = (x + y) * binEntropy (y / (x + y)) + negMulLog (x + y) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp
  · have hsne : x + y ≠ 0 := h.ne'
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have e1 : 1 - y / (x + y) = x / (x + y) := by field_simp; ring
    rw [e1]
    have ex : negMulLog x = (x / (x + y)) * negMulLog (x + y) + (x + y) * negMulLog (x / (x + y)) := by
      rw [← negMulLog_mul]; congr 1; field_simp
    have ey : negMulLog y = (y / (x + y)) * negMulLog (x + y) + (x + y) * negMulLog (y / (x + y)) := by
      rw [← negMulLog_mul]; congr 1; field_simp
    have hsum : x / (x + y) + y / (x + y) = 1 := by field_simp
    rw [ex, ey]
    linear_combination (negMulLog (x + y)) * hsum

lemma entropy_eq {α : Type*} [Fintype α] (f : α → ℝ) :
    entropy f = (∑ a, negMulLog (f a)) / Real.log 2 := by
  unfold entropy; rw [Finset.sum_div]

/-- Mutual information of a law of `(U, L)` with binary `L`. -/
lemma mi_formula {U : Type*} [Fintype U] (p : U × Fin 2 → ℝ) (hp0 : ∀ z, 0 ≤ p z)
    (hsum : ∑ z, p z = 1) :
    mutualInfo p = (binEntropy (∑ u, p (u, 1)) -
      ∑ u, (p (u, 0) + p (u, 1)) * binEntropy (p (u, 1) / (p (u, 0) + p (u, 1)))) /
        Real.log 2 := by
  have hL : ∑ u, p (u, 0) = 1 - ∑ u, p (u, 1) := by
    have h := hsum
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_two] at h
    rw [Finset.sum_add_distrib] at h
    linarith
  have hsplit : ∑ u, (negMulLog (p (u, 0)) + negMulLog (p (u, 1))) =
      ∑ u, (p (u, 0) + p (u, 1)) * binEntropy (p (u, 1) / (p (u, 0) + p (u, 1))) +
        ∑ u, negMulLog (p (u, 0) + p (u, 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => negMulLog_split _ _ (hp0 _) (hp0 _))
  unfold mutualInfo
  rw [entropy_eq, entropy_eq, entropy_eq, ← add_div, ← sub_div]
  congr 1
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type]
  rw [hL, binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsplit]
  ring

end A4B3

open A4B3 Real in
/-- Lemma B.3 (BSC strong data-processing inequality), arXiv:2607.25838v2, p. 9: for
`L ∈ {0,1}`, `J = L ⊕ N` with `N ∼ Bern(δ)` independent of `(U, L)` and `0 ≤ δ ≤ 1/2`,
`I(U;J) ≤ (1 − 2δ)² I(U;L)`. -/
theorem solution {U : Type*} [Fintype U] (p : U × Fin 2 → ℝ) (hp : IsLaw p)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    mutualInfo (pushChannel p (bsc δ)) ≤ (1 - 2 * δ) ^ 2 * mutualInfo p := by
  obtain ⟨hp0, hp1⟩ := hp
  have hq0 : ∀ u, pushChannel p (bsc δ) (u, 0) = p (u, 0) * (1 - δ) + p (u, 1) * δ := by
    intro u; simp [pushChannel, bsc, Fin.sum_univ_two]
  have hq1 : ∀ u, pushChannel p (bsc δ) (u, 1) = p (u, 0) * δ + p (u, 1) * (1 - δ) := by
    intro u; simp [pushChannel, bsc, Fin.sum_univ_two]
  have hqnn : ∀ z, 0 ≤ pushChannel p (bsc δ) z := by
    rintro ⟨u, l⟩
    fin_cases l
    · show 0 ≤ pushChannel p (bsc δ) (u, 0)
      rw [hq0]
      have := hp0 (u, 0); have := hp0 (u, 1)
      have : 0 ≤ 1 - δ := by linarith
      positivity
    · show 0 ≤ pushChannel p (bsc δ) (u, 1)
      rw [hq1]
      have := hp0 (u, 0); have := hp0 (u, 1)
      have : 0 ≤ 1 - δ := by linarith
      positivity
  have hqs : ∀ u, pushChannel p (bsc δ) (u, 0) + pushChannel p (bsc δ) (u, 1) =
      p (u, 0) + p (u, 1) := by
    intro u; rw [hq0, hq1]; ring
  have hqsum : ∑ z, pushChannel p (bsc δ) z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rw [Finset.sum_congr rfl (fun u _ => hqs u)]
    rw [← hp1, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  rw [mi_formula _ hqnn hqsum, mi_formula p hp0 hp1]
  set k := 1 - 2 * δ with hk
  have hk0 : 0 ≤ k := by linarith
  -- weights and conditional probabilities
  set s : U → ℝ := fun u => p (u, 0) + p (u, 1) with hsdef
  set a : U → ℝ := fun u => p (u, 1) / s u with hadef
  have hs0 : ∀ u, 0 ≤ s u := fun u => add_nonneg (hp0 _) (hp0 _)
  have hssum : ∑ u, s u = 1 := by
    rw [← hp1, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hsdef]
  have hpa : ∀ u, p (u, 1) = s u * a u := by
    intro u
    by_cases h : s u = 0
    · have h0 := hp0 (u, 0); have h1 := hp0 (u, 1)
      have : p (u, 1) = 0 := by simp only [hsdef] at h; linarith
      rw [this, h, zero_mul]
    · simp only [hadef]; field_simp
  have ha : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    have h0 := hp0 (u, 0); have h1 := hp0 (u, 1)
    simp only [hadef, hsdef, Set.mem_Icc]
    constructor
    · positivity
    · rcases eq_or_lt_of_le (add_nonneg h0 h1) with h | h
      · rw [← h]; simp
      · rw [div_le_one h]; linarith
  have hqa : ∀ u, (pushChannel p (bsc δ) (u, 0) + pushChannel p (bsc δ) (u, 1)) *
      binEntropy (pushChannel p (bsc δ) (u, 1) /
        (pushChannel p (bsc δ) (u, 0) + pushChannel p (bsc δ) (u, 1))) =
      s u * binEntropy (δ + k * a u) := by
    intro u
    rw [hqs u]
    by_cases h : s u = 0
    · have : p (u, 0) + p (u, 1) = 0 := h
      rw [this, zero_mul, h, zero_mul]
    · have : pushChannel p (bsc δ) (u, 1) / (p (u, 0) + p (u, 1)) = δ + k * a u := by
        rw [hq1]
        simp only [hadef, hsdef, hk]
        have h' : p (u, 0) + p (u, 1) ≠ 0 := h
        field_simp
        ring
      rw [this]
  have hQ1 : ∑ u, pushChannel p (bsc δ) (u, 1) = δ + k * ∑ u, s u * a u := by
    have hterm : ∀ u, pushChannel p (bsc δ) (u, 1) = δ * s u + k * (s u * a u) := by
      intro u
      rw [hq1, ← hpa u]
      simp only [hsdef, hk]
      ring
    rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hssum, mul_one]
  have hP1 : ∑ u, p (u, 1) = ∑ u, s u * a u := Finset.sum_congr rfl (fun u _ => hpa u)
  rw [Finset.sum_congr rfl (fun u _ => hqa u), hQ1, hP1]
  -- concavity of `φ(x) = k² h(x) − h(δ + k x)` on `[0,1]`
  have hconc : ConcaveOn ℝ (Set.Icc 0 1)
      (fun x => k ^ 2 * binEntropy x - binEntropy (δ + k * x)) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (f' := fun x => k ^ 2 * (Real.log (1 - x) - Real.log x) -
        (Real.log (1 - (δ + k * x)) - Real.log (δ + k * x)) * k)
      (f'' := fun x => k ^ 2 * (-1 / (1 - x) - 1 / x) -
        (-k / (1 - (δ + k * x)) - k / (δ + k * x)) * k)
    · exact Continuous.continuousOn (by fun_prop)
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hc0 : 0 < δ + k * x := by
        have e : δ + k * x = δ * (1 - x) + (1 - δ) * x := by rw [hk]; ring
        rw [e]
        have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ₀ (by linarith)
        have h2 : 0 < (1 - δ) * x := mul_pos (by linarith) hx0
        linarith
      have hc1 : δ + k * x < 1 := by
        have e : 1 - (δ + k * x) = δ * x + (1 - δ) * (1 - x) := by rw [hk]; ring
        have h1 : 0 ≤ δ * x := mul_nonneg hδ₀ hx0.le
        have h2 : 0 < (1 - δ) * (1 - x) := mul_pos (by linarith) (by linarith)
        linarith
      apply HasDerivAt.hasDerivWithinAt
      have h1 := hasDerivAt_binEntropy hx0.ne' hx1.ne
      have hlin : HasDerivAt (fun x => δ + k * x) k x := by
        simpa using ((hasDerivAt_id x).const_mul k).const_add δ
      have h2 := (hasDerivAt_binEntropy hc0.ne' hc1.ne).comp x hlin
      exact (h1.const_mul (k ^ 2)).sub h2
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hc0 : 0 < δ + k * x := by
        have e : δ + k * x = δ * (1 - x) + (1 - δ) * x := by rw [hk]; ring
        rw [e]
        have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ₀ (by linarith)
        have h2 : 0 < (1 - δ) * x := mul_pos (by linarith) hx0
        linarith
      have hc1 : δ + k * x < 1 := by
        have e : 1 - (δ + k * x) = δ * x + (1 - δ) * (1 - x) := by rw [hk]; ring
        have h1 : 0 ≤ δ * x := mul_nonneg hδ₀ hx0.le
        have h2 : 0 < (1 - δ) * (1 - x) := mul_pos (by linarith) (by linarith)
        linarith
      apply HasDerivAt.hasDerivWithinAt
      have hlin : HasDerivAt (fun x => δ + k * x) k x := by
        simpa using ((hasDerivAt_id x).const_mul k).const_add δ
      have hlin1 : HasDerivAt (fun x => 1 - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hlinc1 : HasDerivAt (fun x => 1 - (δ + k * x)) (-k) x := by
        simpa using hlin.const_sub 1
      have d1 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - x)) x := by
        have := (Real.hasDerivAt_log (by linarith : (1 - x) ≠ 0)).comp x hlin1
        exact this.congr_deriv (by field_simp)
      have d2 : HasDerivAt (fun x => Real.log x) (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx0.ne'
      have d3 : HasDerivAt (fun x => Real.log (1 - (δ + k * x))) (-k / (1 - (δ + k * x))) x := by
        have := (Real.hasDerivAt_log (by linarith : (1 - (δ + k * x)) ≠ 0)).comp x hlinc1
        exact this.congr_deriv (by field_simp)
      have d4 : HasDerivAt (fun x => Real.log (δ + k * x)) (k / (δ + k * x)) x := by
        have := (Real.hasDerivAt_log hc0.ne').comp x hlin
        exact this.congr_deriv (by field_simp)
      exact (((d1.sub d2).const_mul (k ^ 2))).sub ((d3.sub d4).mul_const k)
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      set c := δ + k * x with hc
      have hc0 : 0 < c := by
        have e : c = δ * (1 - x) + (1 - δ) * x := by rw [hc, hk]; ring
        rw [e]
        have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ₀ (by linarith)
        have h2 : 0 < (1 - δ) * x := mul_pos (by linarith) hx0
        linarith
      have hc1 : c < 1 := by
        have e : 1 - c = δ * x + (1 - δ) * (1 - x) := by rw [hc, hk]; ring
        have h1 : 0 ≤ δ * x := mul_nonneg hδ₀ hx0.le
        have h2 : 0 < (1 - δ) * (1 - x) := mul_pos (by linarith) (by linarith)
        linarith
      have key : x * (1 - x) ≤ c * (1 - c) := by
        have e : c * (1 - c) - x * (1 - x) = δ * (1 - δ) * (1 - 2 * x) ^ 2 := by
          rw [hc, hk]; ring
        have : 0 ≤ δ * (1 - δ) * (1 - 2 * x) ^ 2 := by
          have : 0 ≤ 1 - δ := by linarith
          positivity
        linarith
      have hx1' : 0 < 1 - x := by linarith
      have hc1' : 0 < 1 - c := by linarith
      have e1 : -1 / (1 - x) - 1 / x = -(1 / (x * (1 - x))) := by field_simp; ring
      have e2 : -k / (1 - c) - k / c = -(k * (1 / (c * (1 - c)))) := by field_simp; ring
      show k ^ 2 * (-1 / (1 - x) - 1 / x) - (-k / (1 - c) - k / c) * k ≤ 0
      rw [e1, e2]
      have hinv : 1 / (c * (1 - c)) ≤ 1 / (x * (1 - x)) :=
        one_div_le_one_div_of_le (by positivity) key
      have : k ^ 2 * (1 / (c * (1 - c)) - 1 / (x * (1 - x))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (by linarith)
      nlinarith [this]
  have hJ := hconc.le_map_sum (t := Finset.univ) (w := s) (p := a)
    (fun u _ => hs0 u) hssum (fun u _ => ha u)
  simp only [smul_eq_mul] at hJ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hlog.le
  have hexp : ∑ u, s u * (k ^ 2 * binEntropy (a u) - binEntropy (δ + k * a u)) =
      k ^ 2 * ∑ u, s u * binEntropy (a u) - ∑ u, s u * binEntropy (δ + k * a u) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  rw [hexp] at hJ
  linarith
