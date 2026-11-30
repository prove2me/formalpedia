-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_real_convex_hull_sloppy_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:00:43.222959+00:00
-- url     : https://prove2.me/submissions/aa517efb-9fc3-4a2f-ad39-3e77ea88f946

import Mathlib
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma

open MeasureTheory

namespace SSBAux

theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH


lemma sum_prod_pow {J : Type*} [Fintype J] (N : ℕ) (φ : J → ℝ) :
    ∑ g : Fin N → J, ∏ k, φ (g k) = (∑ j, φ j) ^ N := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- one-sided Hoeffding tail for an average of `N` i.i.d. draws from a finite distribution -/
lemma tail {J : Type*} [Fintype J] (N : ℕ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (Z : J → ℝ) (lo : ℝ) (hZ : ∀ j, lo ≤ Z j ∧ Z j ≤ lo + 2)
    (hmean : ∑ j, α j * Z j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (-(N * ε ^ 2 / 2)) := by
  have hH := hoeff_fin (Finset.univ : Finset J) α (fun j _ => hα0 j) hα1 Z lo (lo + 2)
    (by linarith) (fun j _ => hZ j) hmean ε hε
  have hH' : ∑ j, α j * Real.exp (ε * Z j) ≤ Real.exp (ε ^ 2 / 2) := by
    convert hH using 2; ring
  have hind : ∀ g : Fin N → J, (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (ε * (∑ k, Z (g k) - N * ε)) := by
    intro g
    split_ifs with h
    · rw [← Real.exp_zero]; apply Real.exp_le_exp.2
      exact mul_nonneg hε.le (by linarith)
    · exact (Real.exp_pos _).le
  calc ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0)
      ≤ ∑ g : Fin N → J, (∏ k, α (g k)) * Real.exp (ε * (∑ k, Z (g k) - N * ε)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hind g)
          (Finset.prod_nonneg fun k _ => hα0 _)
    _ = Real.exp (-(N * ε ^ 2)) * ∑ g : Fin N → J, ∏ k, (α (g k) * Real.exp (ε * Z (g k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        rw [show ε * (∑ k, Z (g k) - N * ε) = ∑ k, ε * Z (g k) + -(N * ε ^ 2) by
          rw [← Finset.mul_sum]; ring, Real.exp_add]
        ring
    _ = Real.exp (-(N * ε ^ 2)) * (∑ j, α j * Real.exp (ε * Z j)) ^ N := by
        rw [sum_prod_pow N (fun j => α j * Real.exp (ε * Z j))]
    _ ≤ Real.exp (-(N * ε ^ 2)) * Real.exp (ε ^ 2 / 2) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα0 j) (Real.exp_pos _).le) hH' N
    _ = Real.exp (-(N * ε ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end SSBAux


open SSBAux Finset in
theorem solution {X J M : Type*} [Fintype J] [Fintype M] (m N : ℕ) (S : Fin m → X)
    (θ : ℝ) (hθ : 0 < θ) (h : J → X → ℝ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (hc : M → X → ℝ) (hcb : ∀ c x, -1 ≤ hc c x ∧ hc c x ≤ 1)
    (hcov : ∀ j, ∃ c, ∀ i, |h j (S i) - hc c (S i)| ≤ θ) :
    ∃ v : Fin N → M,
      ((univ.filter fun i => 2 * θ <
          |∑ j, α j * h j (S i) - (1 / (N : ℝ)) * ∑ k, hc (v k) (S i)|).card : ℝ) / m ≤
        2 * Real.exp (-(N * θ ^ 2 / 2)) := by
  classical
  choose c hcj using hcov
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    refine ⟨Fin.elim0, ?_⟩
    have hle : ((univ.filter fun i : Fin m => 2 * θ <
        |∑ j, α j * h j (S i) - (1 / ((0 : ℕ) : ℝ)) * ∑ k, hc (Fin.elim0 k) (S i)|).card : ℝ)
          / m ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      rw [div_le_one (by exact_mod_cast hm)]
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero] at hle ⊢
    linarith
  set B := 2 * Real.exp (-(N * θ ^ 2 / 2)) with hB
  -- weights on `J^N`
  set w : (Fin N → J) → ℝ := fun v => ∏ k, α (v k) with hw
  have hw0 : ∀ v, 0 ≤ w v := fun v => prod_nonneg fun k _ => hα0 _
  have hw1 : ∑ v, w v = 1 := by
    simp only [hw]; rw [sum_prod_pow N α, hα1, one_pow]
  set bad : (Fin N → J) → Fin m → Prop := fun v i => 2 * θ <
      |∑ j, α j * h j (S i) - (1 / (N : ℝ)) * ∑ k, hc (c (v k)) (S i)| with hbad
  -- pointwise Hoeffding at each sample point
  have hpt : ∀ i, ∑ v, w v * (if bad v i then (1 : ℝ) else 0) ≤ B := by
    intro i
    set fh := ∑ j, α j * hc (c j) (S i) with hfh
    have hclose : |∑ j, α j * h j (S i) - fh| ≤ θ := by
      rw [hfh, ← sum_sub_distrib]
      calc |∑ j, (α j * h j (S i) - α j * hc (c j) (S i))|
          ≤ ∑ j, |α j * h j (S i) - α j * hc (c j) (S i)| := abs_sum_le_sum_abs _ _
        _ = ∑ j, α j * |h j (S i) - hc (c j) (S i)| := by
            refine sum_congr rfl fun j _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hα0 j)]
        _ ≤ ∑ j, α j * θ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcj j i) (hα0 j)
        _ = θ := by rw [← sum_mul, hα1, one_mul]
    set Z : J → ℝ := fun j => hc (c j) (S i) - fh with hZ
    have hmean : ∑ j, α j * Z j = 0 := by
      simp only [hZ, mul_sub, sum_sub_distrib, ← sum_mul, hα1, one_mul, hfh]; ring
    have hmean' : ∑ j, α j * (-Z j) = 0 := by
      simp only [mul_neg, sum_neg_distrib, hmean, neg_zero]
    have hZr : ∀ j, (-1 - fh) ≤ Z j ∧ Z j ≤ (-1 - fh) + 2 := by
      intro j; have := hcb (c j) (S i); simp only [hZ]; constructor <;> linarith
    have hZr' : ∀ j, (fh - 1) ≤ -Z j ∧ -Z j ≤ (fh - 1) + 2 := by
      intro j; have := hcb (c j) (S i); simp only [hZ]; constructor <;> linarith
    have t1 := tail N α hα0 hα1 Z (-1 - fh) hZr hmean θ hθ
    have t2 := tail N α hα0 hα1 (fun j => -Z j) (fh - 1) hZr' hmean' θ hθ
    have hind : ∀ v : Fin N → J, (if bad v i then (1 : ℝ) else 0) ≤
        (if N * θ < ∑ k, Z (v k) then (1 : ℝ) else 0) +
        (if N * θ < ∑ k, (fun j => -Z j) (v k) then (1 : ℝ) else 0) := by
      intro v
      by_cases hb : bad v i
      · rw [if_pos hb]
        have hsZ : ∑ k, Z (v k) = ∑ k, hc (c (v k)) (S i) - N * fh := by
          simp only [hZ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hgap : θ < |fh - (1 / (N : ℝ)) * ∑ k, hc (c (v k)) (S i)| := by
          have h1 : |∑ j, α j * h j (S i) - (1 / (N : ℝ)) * ∑ k, hc (c (v k)) (S i)| ≤
              |∑ j, α j * h j (S i) - fh| + |fh - (1 / (N : ℝ)) * ∑ k, hc (c (v k)) (S i)| :=
            abs_sub_le _ _ _
          have h2 : 2 * θ < _ := hb
          linarith
        have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
        have heq : fh - (1 / (N : ℝ)) * ∑ k, hc (c (v k)) (S i) =
            -((1 / (N : ℝ)) * ∑ k, Z (v k)) := by
          rw [hsZ]; field_simp; ring
        rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / N)] at hgap
        have hgap2 : N * θ < |∑ k, Z (v k)| := by
          have := mul_lt_mul_of_pos_left hgap hNR
          rwa [← mul_assoc, mul_one_div_cancel hNR.ne', one_mul] at this
        rcases lt_abs.1 hgap2 with h3 | h3
        · rw [if_pos h3]; split_ifs <;> norm_num
        · have h3' : N * θ < ∑ k, (fun j => -Z j) (v k) := by
            simp only [sum_neg_distrib]; exact h3
          rw [if_pos h3']; split_ifs <;> norm_num
      · rw [if_neg hb]; split_ifs <;> norm_num
    calc ∑ v, w v * (if bad v i then (1 : ℝ) else 0)
        ≤ ∑ v, (w v * (if N * θ < ∑ k, Z (v k) then (1 : ℝ) else 0) +
            w v * (if N * θ < ∑ k, (fun j => -Z j) (v k) then (1 : ℝ) else 0)) :=
          sum_le_sum fun v _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hind v) (hw0 v)
      _ ≤ Real.exp (-(N * θ ^ 2 / 2)) + Real.exp (-(N * θ ^ 2 / 2)) := by
          rw [sum_add_distrib]; exact add_le_add t1 t2
      _ = B := by rw [hB]; ring
  -- average of the bad fraction
  set fr : (Fin N → J) → ℝ := fun v => ((univ.filter fun i => bad v i).card : ℝ) / m with hfr
  have havg : ∑ v, w v * fr v ≤ B := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp only [hfr, hm, Nat.cast_zero, div_zero, mul_zero, sum_const_zero]
      rw [hB]; positivity
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have : ∑ v, w v * fr v = (1 / (m : ℝ)) * ∑ i, ∑ v, w v * (if bad v i then (1 : ℝ) else 0) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [hfr, ← mul_sum, sum_boole]
      ring
    rw [this]
    calc (1 / (m : ℝ)) * ∑ i, ∑ v, w v * (if bad v i then (1 : ℝ) else 0)
        ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpt i) (by positivity)
      _ = B := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  -- some draw achieves the average
  by_contra hcon
  push Not at hcon
  have hlt : ∀ v, B < fr v := fun v => by simpa [hfr, hbad] using hcon (fun k => c (v k))
  have hpos : ∃ v, 0 < w v := by
    by_contra hn; push Not at hn
    have : ∑ v, w v ≤ 0 := sum_nonpos fun v _ => hn v
    linarith
  obtain ⟨v0, hv0⟩ := hpos
  have : 0 < ∑ v, w v * (fr v - B) :=
    sum_pos' (fun v _ => mul_nonneg (hw0 v) (by linarith [hlt v]))
      ⟨v0, mem_univ _, mul_pos hv0 (by linarith [hlt v0])⟩
  have : ∑ v, w v * (fr v - B) = ∑ v, w v * fr v - B := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  linarith
