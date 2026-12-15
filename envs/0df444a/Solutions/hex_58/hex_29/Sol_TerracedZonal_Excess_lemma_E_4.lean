-- Prove2me | solution 1 for TerracedZonal.Excess.lemma_E_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:07:28.519107+00:00
-- url     : https://prove2.me/submissions/48fef68d-51c7-4f4c-a0f7-99e7feecf00b

import Definitions.hex_eb.hex_34.Def_TerracedZonal_Excess_ContinuumCosts

open Set

lemma rpow_bdd (e r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs : |s| ≤ r) :
    (1 + s) ^ e ≤ (1 - r) ^ e + (1 + r) ^ e := by
  have h1 : 1 - r ≤ 1 + s := by linarith [neg_abs_le s]
  have h2 : 1 + s ≤ 1 + r := by linarith [le_abs_self s]
  have hp : 0 < 1 - r := by linarith
  rcases le_total 0 e with he | he
  · have := Real.rpow_le_rpow (by linarith) h2 he
    have := Real.rpow_nonneg hp.le e; linarith
  · have := Real.rpow_le_rpow_of_nonpos hp h1 he
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + r) e; linarith

lemma L1 (β r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : ∃ M, 0 ≤ M ∧ ∀ t, |t| ≤ r →
    |(1 + t) ^ β - 1| ≤ M * |t| := by
  refine ⟨|β| * ((1 - r) ^ (β - 1) + (1 + r) ^ (β - 1)), by
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (β - 1)
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + r) (β - 1)
    positivity, fun t ht => ?_⟩
  have hsub : ∀ s ∈ uIcc 0 t, |s| ≤ |t| := by
    intro s hs
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
    · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => (1 + s) ^ β) (f' := fun s => β * (1 + s) ^ (β - 1))
    (s := uIcc 0 t) (C := |β| * ((1 - r) ^ (β - 1) + (1 + r) ^ (β - 1)))
    (fun s hs => by
      have hs' := hsub s hs
      have hpos : 0 < 1 + s := by linarith [neg_abs_le s]
      have := ((hasDerivAt_id s).const_add 1).rpow_const (p := β) (Or.inl hpos.ne')
      convert this.hasDerivWithinAt using 1 <;> simp)
    (fun s hs => by
      have hs' := hsub s hs
      have hpos : 0 < 1 + s := by linarith [neg_abs_le s]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      exact mul_le_mul_of_nonneg_left (rpow_bdd _ r hr0 hr1 s (hs'.trans ht)) (abs_nonneg _))
    (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using key

lemma L2 (β r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : ∃ K, 0 ≤ K ∧ ∀ t, |t| ≤ r →
    |(1 + t) ^ β - 1 - β * t| ≤ K * t ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := L1 (β - 1) r hr0 hr1
  refine ⟨|β| * M, by positivity, fun t ht => ?_⟩
  have hsub : ∀ s ∈ uIcc 0 t, |s| ≤ |t| := by
    intro s hs
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
    · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => (1 + s) ^ β - β * s) (f' := fun s => β * ((1 + s) ^ (β - 1) - 1))
    (s := uIcc 0 t) (C := |β| * M * |t|)
    (fun s hs => by
      have hs' := hsub s hs
      have hpos : 0 < 1 + s := by linarith [neg_abs_le s]
      have := (((hasDerivAt_id s).const_add 1).rpow_const (p := β) (Or.inl hpos.ne')).sub
        ((hasDerivAt_id s).const_mul β)
      exact (this.congr_deriv (by simp; ring)).hasDerivWithinAt)
    (fun s hs => by
      have hs' := hsub s hs
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (hM s (hs'.trans ht)).trans (mul_le_mul_of_nonneg_left hs' hM0))
    (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_zero, Real.one_rpow, mul_zero, sub_zero] at key
  rw [show (1 + t) ^ β - 1 - β * t = (1 + t) ^ β - β * t - 1 by ring]
  calc _ ≤ |β| * M * |t| * |t| := key
    _ = |β| * M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma term_deriv (α ybar δ : ℝ) (hb : 0 < ybar) (hy : 0 < ybar + δ) :
    HasDerivAt (fun m : ℝ => (m - (ybar + δ)) ^ 2 / ((ybar + δ) ^ (1 - α) * m ^ α))
      ((-2 * (δ / ybar) - α * (δ / ybar) ^ 2) / (1 + δ / ybar) ^ (1 - α)) ybar := by
  have hn : HasDerivAt (fun m : ℝ => (m - (ybar + δ)) ^ 2) (2 * (ybar - (ybar + δ))) ybar := by
    have := ((hasDerivAt_id ybar).sub_const (ybar + δ)).fun_pow 2
    exact this.congr_deriv (by simp)
  have hd : HasDerivAt (fun m : ℝ => (ybar + δ) ^ (1 - α) * m ^ α)
      ((ybar + δ) ^ (1 - α) * (α * ybar ^ (α - 1))) ybar :=
    (Real.hasDerivAt_rpow_const (Or.inl hb.ne')).const_mul _
  have hP : 0 < (ybar + δ) ^ (1 - α) := Real.rpow_pos_of_pos hy _
  have hQ : 0 < ybar ^ α := Real.rpow_pos_of_pos hb _
  have hR : 0 < ybar ^ (1 - α) := Real.rpow_pos_of_pos hb _
  refine (hn.div hd (by positivity)).congr_deriv ?_
  have e1 : ybar ^ (α - 1) = ybar ^ α / ybar := Real.rpow_sub_one hb.ne' α
  have e2 : (1 + δ / ybar) ^ (1 - α) = (ybar + δ) ^ (1 - α) / ybar ^ (1 - α) := by
    rw [show 1 + δ / ybar = (ybar + δ) / ybar by field_simp, Real.div_rpow hy.le hb.le]
  have e3 : ybar ^ (1 - α) * ybar ^ α = ybar := by
    rw [← Real.rpow_add hb]; simp
  have e4 : ybar ^ α = ybar / ybar ^ (1 - α) := by field_simp; linarith
  rw [e1, e2, e4]
  field_simp
  ring

open TerracedZonal.Excess in
theorem partA : ∀ α r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (ybar : ℝ) (δ : Fin n → ℝ),
      0 < ybar → ∑ k, δ k = 0 → (∀ k, |δ k| ≤ r * ybar) →
        DifferentiableAt ℝ (Fcost α (fun k => ybar + δ k)) ybar ∧
        |deriv (Fcost α (fun k => ybar + δ k)) ybar - (2 - 3 * α) * ∑ k, δ k ^ 2 / ybar ^ 2|
          ≤ C * ∑ k, |δ k| ^ 3 / ybar ^ 3 := by
  intro α r hr0 hr1
  obtain ⟨K, hK0, hK⟩ := L2 (α - 1) r hr0 hr1
  refine ⟨|α * (α - 1)| + (2 + |α|) * K, fun n _ ybar δ hb hsum hδ => ?_⟩
  have ht : ∀ k, |δ k / ybar| ≤ r := fun k => by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact hδ k
  have hpos : ∀ k, 0 < ybar + δ k := fun k => by
    have := hδ k; have := neg_abs_le (δ k); nlinarith
  have hD : HasDerivAt (Fcost α (fun k => ybar + δ k))
      (∑ k, (-2 * (δ k / ybar) - α * (δ k / ybar) ^ 2) / (1 + δ k / ybar) ^ (1 - α)) ybar := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => term_deriv α ybar (δ k) hb (hpos k))
    unfold Fcost
    exact this
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.deriv]
  have hst : ∑ k, δ k / ybar = 0 := by rw [← Finset.sum_div, hsum, zero_div]
  have e1 : ∀ k, δ k ^ 2 / ybar ^ 2 = (δ k / ybar) ^ 2 := fun k => by rw [div_pow]
  have e2 : ∀ k, |δ k| ^ 3 / ybar ^ 3 = |δ k / ybar| ^ 3 := fun k => by
    rw [abs_div, abs_of_pos hb, div_pow]
  simp_rw [e1, e2]
  have ered : ∑ k, (-2 * (δ k / ybar) - α * (δ k / ybar) ^ 2) / (1 + δ k / ybar) ^ (1 - α)
      - (2 - 3 * α) * ∑ k, (δ k / ybar) ^ 2
      = ∑ k, ((-2 * (δ k / ybar) - α * (δ k / ybar) ^ 2) / (1 + δ k / ybar) ^ (1 - α)
          + 2 * (δ k / ybar) - (2 - 3 * α) * (δ k / ybar) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hst]
    ring
  rw [ered, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  set t := δ k / ybar
  have htk := ht k
  have ht1 : |t| ≤ 1 := by linarith
  have h1t : 0 < 1 + t := by linarith [neg_abs_le t]
  set φ := (1 + t) ^ (α - 1) with hφ
  have hinv : (-2 * t - α * t ^ 2) / (1 + t) ^ (1 - α) = (-2 * t - α * t ^ 2) * φ := by
    rw [hφ, show α - 1 = -(1 - α) by ring, Real.rpow_neg h1t.le, div_eq_mul_inv]
  rw [hinv]
  set h := φ - 1 - (α - 1) * t with hh
  have hhb : |h| ≤ K * t ^ 2 := hK t htk
  have eq : (-2 * t - α * t ^ 2) * φ + 2 * t - (2 - 3 * α) * t ^ 2
      = -(α * (α - 1)) * t ^ 3 + (-2 * t - α * t ^ 2) * h := by rw [hh]; ring
  rw [eq]
  have hat : |t| ^ 2 = t ^ 2 := sq_abs t
  have b1 : |-(α * (α - 1)) * t ^ 3| = |α * (α - 1)| * |t| ^ 3 := by
    rw [abs_mul, abs_neg, abs_pow]
  have b2 : |-2 * t - α * t ^ 2| ≤ (2 + |α|) * |t| := by
    calc |-2 * t - α * t ^ 2| ≤ |-2 * t| + |α * t ^ 2| := abs_sub _ _
      _ = 2 * |t| + |α| * (|t| * |t|) := by
          rw [abs_mul, abs_mul, abs_neg, abs_two, abs_pow]; ring
      _ ≤ 2 * |t| + |α| * (|t| * 1) := by gcongr
      _ = (2 + |α|) * |t| := by ring
  have b3 : |(-2 * t - α * t ^ 2) * h| ≤ (2 + |α|) * K * |t| ^ 3 := by
    rw [abs_mul]
    calc |-2 * t - α * t ^ 2| * |h| ≤ ((2 + |α|) * |t|) * (K * t ^ 2) :=
          mul_le_mul b2 hhb (abs_nonneg _) (by positivity)
      _ = (2 + |α|) * K * |t| ^ 3 := by rw [← hat]; ring
  calc _ ≤ |-(α * (α - 1)) * t ^ 3| + |(-2 * t - α * t ^ 2) * h| := abs_add_le _ _
    _ ≤ _ := by rw [b1]; linarith

open TerracedZonal.Excess in
theorem partB : ∀ α : ℝ, α = 2 / 3 ↔
      ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (ybar : ℝ) (δ : Fin n → ℝ),
        0 < ybar → ∑ k, δ k = 0 → (∀ k, |δ k| ≤ r * ybar) →
          |deriv (Fcost α (fun k => ybar + δ k)) ybar| ≤ C * ∑ k, |δ k| ^ 3 / ybar ^ 3 := by
  intro α
  constructor
  · rintro rfl r hr0 hr1
    obtain ⟨C, hC⟩ := partA (2/3) r hr0 hr1
    refine ⟨C, fun n hn ybar δ hb hs hd => ?_⟩
    have := (hC n hn ybar δ hb hs hd).2
    norm_num at this
    exact this
  · intro h
    by_contra hα
    obtain ⟨C, hC⟩ := h (1/2) (by norm_num) (by norm_num)
    obtain ⟨Ca, hCa⟩ := partA α (1/2) (by norm_num) (by norm_num)
    have hc : 0 < |2 - 3 * α| := abs_pos.2 (fun e => hα (by linarith))
    set c := |2 - 3 * α|
    set S := |C| + |Ca|
    have hS : 0 ≤ S := by positivity
    set ε := min (1/2 : ℝ) (c / (2 * (S + 1))) with hεdef
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε2 : ε ≤ 1/2 := min_le_left _ _
    have hε3 : ε * (2 * (S + 1)) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hsum : ∑ k, (![ε, -ε] : Fin 2 → ℝ) k = 0 := by simp [Fin.sum_univ_two]
    have hbd : ∀ k, |(![ε, -ε] : Fin 2 → ℝ) k| ≤ 1/2 * 1 := by
      intro k; fin_cases k <;> simp [abs_of_pos hε] <;> linarith
    have h1 := hC 2 (by norm_num) 1 ![ε, -ε] one_pos hsum hbd
    have h2 := (hCa 2 (by norm_num) 1 ![ε, -ε] one_pos hsum hbd).2
    set D := deriv (Fcost α (fun k => (1:ℝ) + (![ε, -ε] : Fin 2 → ℝ) k)) 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, div_one,
      abs_neg, abs_of_pos hε, neg_sq] at h1 h2
    have key : c * (2 * ε ^ 2) ≤ S * (2 * ε ^ 3) := by
      have e : c * (2 * ε ^ 2) = |(2 - 3 * α) * (ε ^ 2 + ε ^ 2)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < ε ^ 2 + ε ^ 2)]; ring
      rw [e]
      have t1 : |(2 - 3 * α) * (ε ^ 2 + ε ^ 2)| ≤ |D| + |D - (2 - 3 * α) * (ε ^ 2 + ε ^ 2)| := by
        have := abs_sub (D) (D - (2 - 3 * α) * (ε ^ 2 + ε ^ 2))
        simpa using this
      have t2 : C * (ε ^ 3 + ε ^ 3) ≤ |C| * (2 * ε ^ 3) := by
        have := le_abs_self C; nlinarith [pow_pos hε 3]
      have t3 : Ca * (ε ^ 3 + ε ^ 3) ≤ |Ca| * (2 * ε ^ 3) := by
        have := le_abs_self Ca; nlinarith [pow_pos hε 3]
      linarith
    have key2 : c ≤ S * ε := by
      have : 0 < 2 * ε ^ 2 := by positivity
      nlinarith
    nlinarith

open TerracedZonal.Excess in
theorem solution :
    (∀ α r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (ybar : ℝ) (δ : Fin n → ℝ),
      0 < ybar → ∑ k, δ k = 0 → (∀ k, |δ k| ≤ r * ybar) →
        DifferentiableAt ℝ (Fcost α (fun k => ybar + δ k)) ybar ∧
        |deriv (Fcost α (fun k => ybar + δ k)) ybar - (2 - 3 * α) * ∑ k, δ k ^ 2 / ybar ^ 2|
          ≤ C * ∑ k, |δ k| ^ 3 / ybar ^ 3) ∧
    (∀ α : ℝ, α = 2 / 3 ↔
      ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (ybar : ℝ) (δ : Fin n → ℝ),
        0 < ybar → ∑ k, δ k = 0 → (∀ k, |δ k| ≤ r * ybar) →
          |deriv (Fcost α (fun k => ybar + δ k)) ybar| ≤ C * ∑ k, |δ k| ^ 3 / ybar ^ 3) :=
  ⟨partA, partB⟩
