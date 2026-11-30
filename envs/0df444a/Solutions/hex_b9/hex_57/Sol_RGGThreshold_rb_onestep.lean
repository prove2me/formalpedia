-- Prove2me | solution 1 for RGGThreshold.rb_onestep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:53:25.881128+00:00
-- url     : https://prove2.me/submissions/cb5fa3a5-f3eb-4fef-9014-e283ccff45e1

import Mathlib
import Theorems.hex_06.hex_2c.Thm_RGGThreshold_rb_52a
import Theorems.hex_ed.hex_78.Thm_RGGThreshold_rb_54
import Theorems.hex_62.hex_5f.Thm_RGGThreshold_rb_alg

open MeasureTheory ProbabilityTheory
open RGGThreshold

namespace RBOStep

lemma pdf_pos (x : ℝ) : 0 < gaussPDF x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma integrable_pdf : Integrable gaussPDF := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (0 : ℝ))
    (by norm_num)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_zero, one_mul]
  simp [gaussPDF, gaussianPDFReal_def]
  left; ring_nf

lemma cdf_eq_integral (t : ℝ) : gaussCDF t = ∫ x in Set.Iic t, gaussPDF x := by
  rw [gaussCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic fun x _ => (pdf_pos x).le

lemma cdf_pos (t : ℝ) : 0 < gaussCDF t := by
  rw [cdf_eq_integral, integral_pos_iff_support_of_nonneg (fun x => (pdf_pos x).le)
    integrable_pdf.integrableOn]
  have : Function.support gaussPDF = Set.univ := by
    ext x; simp [(pdf_pos x).ne']
  rw [this, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma phiS_pos {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (s : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : 0 < PhiS p d H s W i j := by
  unfold PhiS; split_ifs <;> exact cdf_pos _

lemma phiProd_pos {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (lo s : ℕ)
    (W : Fin n → Fin n → ℝ) : 0 < phiProd p d H lo s W := by
  unfold phiProd
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split_ifs
  · exact phiS_pos _ _ _ _ _ _ _
  · exact one_pos

lemma pi_restrict_eq {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (A : Fin n → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    Measure.pi (fun i => (μ i).restrict (A i)) =
      (∏ i, μ i (A i)) • Measure.pi (fun i => cond (μ i) (A i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i), mul_comm, cond_mul_eq_inter (hA i), Set.inter_comm]

lemma int_ind {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (A : Fin n → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (g : (Fin n → ℝ) → ℝ) :
    ∫ u, (Set.univ.pi A).indicator g u ∂(Measure.pi μ) =
      (∏ i, (μ i).real (A i)) * ∫ u, g u ∂(Measure.pi fun i => cond (μ i) (A i)) := by
  rw [integral_indicator (MeasurableSet.univ_pi hA), Measure.restrict_pi_pi,
    pi_restrict_eq μ A hA, integral_smul_measure, smul_eq_mul, ENNReal.toReal_prod]
  rfl

lemma tW_colUpd_lt {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (j k : Fin n)
    (hk : k < v) : tW (colUpd t v u) j k = tW t j k := by
  unfold tW colUpd
  have hkv : k ≠ v := ne_of_lt hk
  simp only [hkv, if_false]
  split_ifs with h1 h2
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l < k
    · have : l ≠ v := ne_of_lt (hl.trans hk)
      simp [hl, this]
    · simp [hl]
  · refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l < j
    · have : l ≠ v := ne_of_lt (hl.trans (h2 ▸ hk))
      simp [hl, this]
    · simp [hl]
  · rfl

lemma tW_colUpd_vv {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) :
    tW (colUpd t v u) v v = rres t v v.val := by
  unfold tW colUpd rres
  simp only [lt_irrefl, if_false, if_true]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l < v
  · have : l ≠ v := ne_of_lt hl
    have hl' : l.val < v.val := hl
    simp [this, hl, hl']
  · have hl' : ¬ l.val < v.val := hl
    simp [hl, hl']

lemma tW_colUpd_iv {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (i : Fin n)
    (hi : v < i) : tW (colUpd t v u) i v = u i * rres t i v.val := by
  unfold tW colUpd rres
  simp only [hi, if_true]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l < v
  · have : l ≠ v := ne_of_lt hl
    have hl' : l.val < v.val := hl
    simp [this, hl, hl']
  · have hl' : ¬ l.val < v.val := hl
    simp [hl, hl']

lemma tW_colUpd_gt {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (k : Fin n)
    (hk : v < k) : tW (colUpd t v u) v k = 0 := by
  unfold tW
  have h1 : ¬ k < v := not_lt.2 hk.le
  have h2 : k ≠ v := ne_of_gt hk
  simp [h1, h2]

lemma ip_colUpd {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (i : Fin n)
    (hi : v < i) :
    ∑ k, tW (colUpd t v u) v k * tW (colUpd t v u) i k =
      ipUpTo v.val (tW t) i v + u i * rres t i v.val * rres t v v.val := by
  unfold ipUpTo
  have e : u i * rres t i v.val * rres t v v.val =
      ∑ k : Fin n, (if k = v then u i * rres t i v.val * rres t v v.val else 0) := by
    rw [Finset.sum_ite_eq']; simp
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy k v with hk | hk | hk
  · have hk' : k.val < v.val := hk
    rw [tW_colUpd_lt t v u v k hk, tW_colUpd_lt t v u i k hk]
    simp [hk', ne_of_lt hk]; ring
  · subst hk
    rw [tW_colUpd_vv, tW_colUpd_iv t k u i hi]
    simp; ring
  · have hk' : ¬ k.val < v.val := by have : v.val < k.val := hk; omega
    rw [tW_colUpd_gt t v u k hk]
    simp [hk', ne_of_gt hk]

lemma meas_agreeI {n : ℕ} (τ : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (t : Fin n → Fin n → ℝ) (i : Fin n) : MeasurableSet (agreeI τ H v t i) := by
  unfold agreeI
  have hm : MeasurableSet {x : ℝ | τ ≤ ipUpTo v.val (tW t) i v + x * rres t i v.val * rres t v v.val} :=
    measurableSet_le measurable_const (by fun_prop)
  by_cases h : H.Adj v i
  · simpa [h] using hm
  · simpa [h] using (measurableSet_lt (by fun_prop :
      Measurable fun x : ℝ => ipUpTo v.val (tW t) i v + x * rres t i v.val * rres t v v.val)
      measurable_const)

lemma one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.exp_one_lt_d9
  linarith

end RBOStep

open RBOStep in
open Classical in
theorem solution : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∫ u, (if (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ∧
        truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
      else 0) ∂(colLaw n d v) ≤
    prodPhi p d H v.val (tW t) * Real.exp (Zs p H v.val (tW t) +
      (fHs d p H v.val - fHs d p H (v.val + 1)) + C * Real.log n ^ B * Rerr n d p) := by
  intro K hK
  obtain ⟨C1, B1, N1, hC1, h52⟩ := rb_52a K hK
  obtain ⟨C2, B2, N2, hC2, h54⟩ := rb_54 K hK
  refine ⟨C1 + C2, max B1 B2, max (max N1 N2) 3, by linarith, ?_⟩
  intro n hn p hp hp3 d hd1 hd2 hd3 τ hτ H hH v hv t hPi
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hL : 1 ≤ Real.log n := one_le_log hn3
  have hL0 : 0 ≤ Real.log n := by linarith
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hpowB1 : Real.log n ^ B1 ≤ Real.log n ^ (max B1 B2) := pow_le_pow_right₀ hL (le_max_left _ _)
  have hpowB2 : Real.log n ^ B2 ≤ Real.log n ^ (max B1 B2) := pow_le_pow_right₀ hL (le_max_right _ _)
  have hrp : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hrp (pow_pos (by linarith) _)) hp
  have hp1 : p < 1 := by linarith
  have hpB1 : (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B1 ≤ p :=
    le_trans (mul_le_mul_of_nonneg_left hpowB1 hrp.le) hp
  have hpB2 : (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B2 ≤ p :=
    le_trans (mul_le_mul_of_nonneg_left hpowB2 hrp.le) hp
  have hn2p : 0 ≤ (n : ℝ) ^ 2 * p := by positivity
  have hdB1 : C1 * (n : ℝ) ^ 2 * p * Real.log n ^ B1 ≤ d := by
    refine le_trans ?_ hd1
    have : C1 * ((n : ℝ) ^ 2 * p) * Real.log n ^ B1 ≤
        (C1 + C2) * ((n : ℝ) ^ 2 * p) * Real.log n ^ (max B1 B2) := by
      apply mul_le_mul _ hpowB1 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hn2p
    calc C1 * (n : ℝ) ^ 2 * p * Real.log n ^ B1 = C1 * ((n : ℝ) ^ 2 * p) * Real.log n ^ B1 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hdB2 : C2 * (n : ℝ) ^ 2 * p * Real.log n ^ B2 ≤ d := by
    refine le_trans ?_ hd1
    have : C2 * ((n : ℝ) ^ 2 * p) * Real.log n ^ B2 ≤
        (C1 + C2) * ((n : ℝ) ^ 2 * p) * Real.log n ^ (max B1 B2) := by
      apply mul_le_mul _ hpowB2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hn2p
    calc C2 * (n : ℝ) ^ 2 * p * Real.log n ^ B2 = C2 * ((n : ℝ) ^ 2 * p) * Real.log n ^ B2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have A52 := h52 n hn1 p hpB1 hp3 d hdB1 hd2 hd3 τ hτ H hH v hv t hPi
  have A54 := h54 n hn2 p hpB2 hp3 d hdB2 hd2 hd3 τ hτ H hH v hv t hPi
  have Alg := rb_alg p hp0 hp1 d H v
  -- notation
  set W := tW t with hW
  set A : Fin n → Set ℝ := fun i => if v < i then agreeI τ H v t i else Set.univ with hAdef
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i; simp only [hAdef]; split_ifs
    · exact meas_agreeI τ H v t i
    · exact MeasurableSet.univ
  set g : (Fin n → ℝ) → ℝ := fun u =>
    if truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
    then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
      Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
    else 0 with hg
  set g' : (Fin n → ℝ) → ℝ := fun u =>
    if truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) /
          phiProd p d H (v.val + 1) v.val (tW t) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)) - Zs p H v.val (tW t))
      else 0 with hg'
  -- step 1: integrand is an indicator
  have hagree : ∀ u : Fin n → ℝ,
      (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ↔
        u ∈ Set.univ.pi A := by
    intro u
    simp only [Set.mem_univ_pi, hAdef]
    refine forall_congr' fun i => ?_
    by_cases hi : v < i
    · simp only [hi, if_true, true_imp_iff]
      show _ ↔ ((τ ≤ ipUpTo v.val (tW t) i v + u i * rres t i v.val * rres t v v.val) ↔ H.Adj v i)
      rw [← ip_colUpd t v u i hi]
      have hvi : v ≠ i := ne_of_lt hi
      simp only [tGraph, hvi, ne_eq, not_false_eq_true, true_and]
    · simp [hi]
  have step1 : (fun u => (if (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ∧
        truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
      else 0)) = (Set.univ.pi A).indicator g := by
    funext u
    by_cases ha : u ∈ Set.univ.pi A
    · rw [Set.indicator_of_mem ha]
      have := (hagree u).2 ha
      simp only [hg]
      by_cases hc : truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      · rw [if_pos ⟨this, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2), if_neg hc]
    · rw [Set.indicator_of_notMem ha]
      have : ¬ (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) :=
        fun h => ha ((hagree u).1 h)
      simp [this]
  rw [step1]
  -- step 2: factorization
  have hcl : colLaw n d v = Measure.pi (fun i => tComp n d i v) := rfl
  rw [hcl, int_ind (fun i => tComp n d i v) A hAm g]
  have hstar : Measure.pi (fun i => cond (tComp n d i v) (A i)) = starLaw n d τ H v t := by
    unfold starLaw
    congr 1
    funext i
    by_cases hi : v < i
    · simp [hAdef, tComp, hi]
    · simp [hAdef, tComp, hi]
  rw [hstar]
  have hprob : (∏ i, (tComp n d i v).real (A i)) =
      ∏ i : Fin n, (if v < i then (sphMarg (d - v.val)).real (agreeI τ H v t i) else 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : v < i
    · simp [hAdef, tComp, hi]
    · simp [hAdef, tComp, hi]
  rw [hprob]
  -- step 3: g = K0 * g'
  set K0 := phiProd p d H (v.val + 1) v.val W * Real.exp (Zs p H v.val W) with hK0
  have hppos : 0 < phiProd p d H (v.val + 1) v.val W := phiProd_pos _ _ _ _ _ _
  have hgg : ∀ u, g u = K0 * g' u := by
    intro u
    simp only [hg, hg', hK0, hW]
    split_ifs
    · have e : prodPhi p d H (v.val + 1) (tW (colUpd t v u)) =
          phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) := rfl
      have hPne : phiProd p d H (v.val + 1) v.val (tW t) ≠ 0 := hppos.ne'
      rw [e, Real.exp_sub]
      field_simp
    · ring
  have hint : ∫ u, g u ∂(starLaw n d τ H v t) = K0 * ∫ u, g' u ∂(starLaw n d τ H v t) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall hgg)
  rw [hint]
  have hg'0 : 0 ≤ ∫ u, g' u ∂(starLaw n d τ H v t) := by
    refine integral_nonneg fun u => ?_
    simp only [hg']
    split_ifs
    · exact mul_nonneg (div_nonneg (phiProd_pos _ _ _ _ _ _).le hppos.le) (Real.exp_pos _).le
    · exact le_refl 0
  have hP0 : 0 ≤ ∏ i : Fin n, (if v < i then (sphMarg (d - v.val)).real (agreeI τ H v t i) else 1) := by
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · exact measureReal_nonneg
    · exact zero_le_one
  have hK00 : 0 ≤ K0 := mul_nonneg hppos.le (Real.exp_pos _).le
  -- prodPhi v W decomposition
  have hdec : prodPhi p d H v.val W =
      (∏ i : Fin n, if v < i then PhiS p d H v.val W v i else 1) * phiProd p d H (v.val + 1) v.val W := by
    have e1 : (∏ i : Fin n, ∏ j : Fin n, (if i = v ∧ i < j then PhiS p d H v.val W i j else 1)) =
        ∏ i : Fin n, if v < i then PhiS p d H v.val W v i else 1 := by
      rw [Finset.prod_eq_single v]
      · refine Finset.prod_congr rfl fun j _ => ?_; simp
      · intro i _ hi; exact Finset.prod_eq_one fun j _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [← e1]; unfold prodPhi phiProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hiv : i = v
    · subst hiv; simp
    · have : (v.val ≤ i.val) ↔ (v.val + 1 ≤ i.val) := by
        have := Fin.val_ne_of_ne hiv; omega
      simp [hiv, this]
  have hR0 : 0 ≤ Rerr n d p := by unfold Rerr; positivity
  have hE : C1 * Real.log n ^ B1 * Rerr n d p + C2 * Real.log n ^ B2 * Rerr n d p ≤
      (C1 + C2) * Real.log n ^ (max B1 B2) * Rerr n d p := by
    have h1 : C1 * Real.log n ^ B1 ≤ C1 * Real.log n ^ (max B1 B2) :=
      mul_le_mul_of_nonneg_left hpowB1 hC1.le
    have h2 : C2 * Real.log n ^ B2 ≤ C2 * Real.log n ^ (max B1 B2) :=
      mul_le_mul_of_nonneg_left hpowB2 hC2.le
    nlinarith
  have hPa0 : 0 ≤ ∏ i : Fin n, (if v < i then PhiS p d H v.val W v i else 1) := by
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · exact (phiS_pos _ _ _ _ _ _ _).le
    · exact zero_le_one
  have hPP0 : 0 ≤ prodPhi p d H v.val W := by rw [hdec]; exact mul_nonneg hPa0 hppos.le
  rw [Alg] at A54
  calc (∏ i : Fin n, (if v < i then (sphMarg (d - v.val)).real (agreeI τ H v t i) else 1)) *
        (K0 * ∫ u, g' u ∂(starLaw n d τ H v t))
      ≤ ((∏ i : Fin n, if v < i then PhiS p d H v.val W v i else 1) *
          Real.exp (C1 * Real.log n ^ B1 * Rerr n d p)) *
        (K0 * Real.exp (fHs d p H v.val - fHs d p H (v.val + 1) +
          C2 * Real.log n ^ B2 * Rerr n d p)) := by
        apply mul_le_mul A52 (mul_le_mul_of_nonneg_left A54 hK00) (mul_nonneg hK00 hg'0)
        exact mul_nonneg hPa0 (Real.exp_pos _).le
    _ = prodPhi p d H v.val W * Real.exp (Zs p H v.val W +
          (fHs d p H v.val - fHs d p H (v.val + 1)) +
          (C1 * Real.log n ^ B1 * Rerr n d p + C2 * Real.log n ^ B2 * Rerr n d p)) := by
        rw [hdec, hK0]
        simp only [Real.exp_add]
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hPP0
        exact Real.exp_le_exp.2 (by linarith)
