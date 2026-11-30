-- Prove2me | solution 1 for HouseAllocLT.LowerBound.deficiency_mean_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:59:36.964807+00:00
-- url     : https://prove2.me/submissions/283e834a-c38e-4c8d-ab6e-4b206aa68029

import Definitions.hex_00.hex_94.Def_HouseAllocLT_LowerBound_prefixList

open scoped BigOperators

namespace HouseAllocLT.LowerBound.AuxDMB
open HouseAllocLT.LowerBound MeasureTheory ProbabilityTheory

lemma card_lt (n h : ℕ) (hh : h ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < h)).card = h := by
  have := Fin.card_filter_val_lt (n := n) (m := h)
  simpa [min_eq_right hh] using this

lemma hoeffding_bern (n h : ℕ) (hn : 1 ≤ n) (hh : h ≤ n) (t : ℝ) :
    (∑ a : Fin n, Real.exp (t * ((if a.val < h then (1:ℝ) else 0) - (h:ℝ) / n))) / n
      ≤ Real.exp (t ^ 2 / 8) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set μ : Measure (Fin n) := (PMF.uniformOfFintype (Fin n)).toMeasure with hμ
  have hP : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set X : Fin n → ℝ := fun a => (if a.val < h then (1:ℝ) else 0) - (h:ℝ) / n
  have hreal : ∀ a : Fin n, μ.real {a} = 1 / n := by
    intro a
    simp only [μ, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp
  have hint : ∀ f : Fin n → ℝ, ∫ a, f a ∂μ = (∑ a, f a) / n := by
    intro f
    rw [integral_fintype (Integrable.of_finite)]
    simp only [hreal, smul_eq_mul]
    rw [← Finset.mul_sum]; field_simp
  have hmean : μ[X] = 0 := by
    rw [hint]
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, card_lt n h hh]
    field_simp; ring
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := X)
    (a := -((h:ℝ)/n)) (b := 1 - (h:ℝ)/n) (Measurable.of_discrete).aemeasurable
    (ae_of_all _ (fun a => by
      simp only [X, Set.mem_Icc]; split_ifs <;> constructor <;> linarith)) hmean
  have hm := hsg.mgf_le t
  have hc : (((‖(1 - (h:ℝ)/n) - -((h:ℝ)/n)‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1/4 := by
    have : (1 - (h:ℝ)/n) - -((h:ℝ)/n) = 1 := by ring
    rw [this]; simp; norm_num
  rw [hc] at hm
  unfold mgf at hm
  rw [hint] at hm
  calc _ ≤ _ := hm
    _ = Real.exp (t ^ 2 / 8) := by congr 1; ring


lemma Z_zero {n : ℕ} (ℓ : Fin n → Fin n) : Z ℓ 0 = 0 := by simp [Z]

lemma exp_def_le {n : ℕ} (ℓ : Fin n → Fin n) (t : ℝ) :
    Real.exp (t * deficiency ℓ) ≤
      ∑ h ∈ Finset.range (n+1), Real.exp (t * ((Z ℓ h : ℝ) - h)) := by
  obtain ⟨h0, hh0, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1)) ⟨0, by simp⟩
    (fun h => Z ℓ h - h)
  have hd : deficiency ℓ = Z ℓ h0 - h0 := heq
  have hnn : ∀ h ∈ Finset.range (n+1), 0 ≤ Real.exp (t * ((Z ℓ h : ℝ) - h)) :=
    fun _ _ => (Real.exp_pos _).le
  by_cases hc : h0 ≤ Z ℓ h0
  · rw [hd, Nat.cast_sub hc]
    exact Finset.single_le_sum hnn hh0
  · rw [hd, Nat.sub_eq_zero_of_le (by omega)]
    have := Finset.single_le_sum hnn (show 0 ∈ Finset.range (n+1) by simp)
    simpa [Z_zero] using this

lemma mgf_Z {n : ℕ} (hn : 1 ≤ n) (h : ℕ) (hh : h ≤ n) (t : ℝ) :
    (∑ ℓ : Fin n → Fin n, Real.exp (t * ((Z ℓ h : ℝ) - h))) / (n:ℝ)^n
      ≤ Real.exp (n * t^2 / 8) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set g : Fin n → ℝ := fun a => Real.exp (t * ((if a.val < h then (1:ℝ) else 0) - (h:ℝ)/n))
    with hg
  have hprod : ∀ ℓ : Fin n → Fin n, Real.exp (t * ((Z ℓ h : ℝ) - h)) = ∏ i, g (ℓ i) := by
    intro ℓ
    rw [← Real.exp_sum]; congr 1
    rw [← Finset.mul_sum]; congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Z, Nat.add_one_le_iff]
    rw [Finset.sum_boole]
    field_simp
  simp_rw [hprod]
  rw [← Fintype.sum_pow, ← div_pow]
  rw [show n * t^2 / 8 = (n:ℕ) * (t^2/8) by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    hnpos.le)
  exact hoeffding_bern n h hn hh t

theorem main {n : ℕ} (hn : 1 ≤ n) :
    profileAverage (fun ℓ : Fin n → Fin n => (deficiency ℓ : ℝ)) ≤ deviationBound n := by
  set m := profileAverage (fun ℓ : Fin n → Fin n => (deficiency ℓ : ℝ)) with hm
  set L := Real.log ((n:ℝ)+1) with hL
  set s := deviationBound n with hsdef
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hs2 : s^2 = n * L / 2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  set t := 4 * s / n with ht
  have htpos : 0 < t := by positivity
  have hN : (0:ℝ) < (n:ℝ)^n := by positivity
  have hcard : ((Finset.univ : Finset (Fin n → Fin n)).card : ℝ) = (n:ℝ)^n := by simp
  have hJ : Real.exp (t * m) ≤ (∑ ℓ : Fin n → Fin n, Real.exp (t * deficiency ℓ)) / (n:ℝ)^n := by
    have := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun _ => 1/(n:ℝ)^n)
      (p := fun ℓ : Fin n → Fin n => t * (deficiency ℓ : ℝ)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    have e1 : (∑ x : Fin n → Fin n, 1 / (n:ℝ) ^ n * (t * (deficiency x : ℝ))) = t * m := by
      rw [hm]; unfold profileAverage
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    have e2 : (∑ x : Fin n → Fin n, 1 / (n:ℝ) ^ n * Real.exp (t * (deficiency x : ℝ))) =
        (∑ ℓ : Fin n → Fin n, Real.exp (t * deficiency ℓ)) / (n:ℝ)^n := by
      rw [← Finset.mul_sum]; ring
    rw [e1, e2] at this
    exact this
  have hsum : (∑ ℓ : Fin n → Fin n, Real.exp (t * deficiency ℓ)) / (n:ℝ)^n ≤
      ((n:ℝ)+1) * Real.exp (n * t^2 / 8) := by
    calc (∑ ℓ : Fin n → Fin n, Real.exp (t * deficiency ℓ)) / (n:ℝ)^n
        ≤ (∑ ℓ : Fin n → Fin n, ∑ h ∈ Finset.range (n+1),
            Real.exp (t * ((Z ℓ h : ℝ) - h))) / (n:ℝ)^n :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ℓ _ => exp_def_le ℓ t)) hN.le
      _ = ∑ h ∈ Finset.range (n+1), (∑ ℓ : Fin n → Fin n,
            Real.exp (t * ((Z ℓ h : ℝ) - h))) / (n:ℝ)^n := by
          rw [Finset.sum_comm, Finset.sum_div]
      _ ≤ ∑ h ∈ Finset.range (n+1), Real.exp (n * t^2 / 8) :=
          Finset.sum_le_sum (fun h hh => mgf_Z hn h (by simp at hh; omega) t)
      _ = ((n:ℝ)+1) * Real.exp (n * t^2 / 8) := by simp
  have hexp : Real.exp (t * m) ≤ Real.exp (L + n * t^2 / 8) := by
    rw [Real.exp_add, hL, Real.exp_log (by linarith)]
    exact hJ.trans hsum
  have h1 := Real.exp_le_exp.mp hexp
  have h2 : (n:ℝ) * t^2 / 8 = L := by
    rw [ht]; field_simp; rw [hs2]; ring
  have h3 : t * s = 2 * L := by
    rw [ht]; field_simp; nlinarith [hs2]
  have : t * m ≤ t * s := by linarith
  exact le_of_mul_le_mul_left this htpos

end HouseAllocLT.LowerBound.AuxDMB

open HouseAllocLT.LowerBound in
theorem solution {n : ℕ} (hn : 1 ≤ n) :
    profileAverage (fun ℓ : Fin n → Fin n => (deficiency ℓ : ℝ)) ≤ deviationBound n :=
  HouseAllocLT.LowerBound.AuxDMB.main hn
