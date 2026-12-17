-- Prove2me | solution 1 for BKMultiUnit.pareto_reserve_minorant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:56:47.991891+00:00
-- url     : https://prove2.me/submissions/14d8106a-6d3d-47c7-a9ef-1864c29c9847

import Theorems.hex_c7.hex_e8.Thm_SinglePointPricing_Det_lemma_1
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Mathlib

open BKMultiUnit SinglePointPricing.Det MeasureTheory Set
open scoped ENNReal

private lemma tail_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (v : ℝ) :
    sf μ v = 1 - cdfLeft μ v := by
  rw [sf,← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma segment_bound {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {μ : Measure ℝ} (hμ : IsValueDist μ)
    (hSR : IsAlphaSR (1-l) μ) {r : ℝ} (hr : 0 < r) (hp : 0 < sf μ r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    GammaA (1-l) (GammaAInv (1-l) (sf μ r)*t) ≤ sf μ (t*r) := by
  let _ := hμ.1
  have hz : sf μ 0 = 1 := by simp [tail_eq,cdfLeft,hμ.2]
  have H := (lemma_1 (1-l) ⟨sub_nonneg.mpr hl.2,by linarith [hl.1]⟩ μ hμ.2 hSR 0 r le_rfl hr.le hp).1
    (t*r) ⟨mul_nonneg ht.1 hr.le,by nlinarith [mul_le_mul_of_nonneg_right ht.2 hr.le]⟩
  simpa [hz,mul_assoc, mul_div_assoc,hr.ne'] using H

private lemma gp_segment {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) {μ : Measure ℝ} (hμ : IsValueDist μ)
    (hSR : IsAlphaSR (1-l) μ) {r : ℝ} (hr : 0 < r) (hp : 0 < sf μ r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1+((1/sf μ r)^l-1)*t)^(-1/l) ≤ sf μ (t*r) := by
  have H := segment_bound ⟨hl.1.le,hl.2⟩ hμ hSR hr hp ht
  rw [GammaA,GammaAInv,if_neg (by linarith [hl.1] : 1-l ≠ 1),if_neg (by linarith [hl.1] : 1-l ≠ 1),
    sub_sub_cancel,show l*((sf μ r ^ (-l) - 1)/l*t)=(sf μ r^(-l)-1)*t by field_simp [hl.1.ne']] at H
  simpa [div_eq_mul_inv,Real.rpow_neg hp.le,Real.inv_rpow hp.le] using H

private lemma gp_cap {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) {μ : Measure ℝ} (hμ : IsValueDist μ)
    (hSR : IsAlphaSR (1-l) μ) {r : ℝ} (hr : 0 < r) (hp : 0 < sf μ r) (hm : IsMonopolyReserve μ r) :
    (1-l)*(1/sf μ r)^l ≤ 1 := by
  let _ := hμ.1
  let a := (1/sf μ r)^l-1
  have hp1 : sf μ r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
  have hap : 0 ≤ a := sub_nonneg.mpr (Real.one_le_rpow ((one_le_div hp).mpr hp1) hl.1.le)
  have hpa : 0 < 1+a := by linarith
  let f (t : ℝ) := t*(1+a*t)^(-1/l)
  have h1 : f 1 = sf μ r := by
    dsimp [f,a]
    rw [mul_one,one_mul,add_sub_cancel,← Real.rpow_mul (one_div_pos.mpr hp).le,show l*(-1/l) = -1 by field_simp [hl.1.ne'],Real.rpow_neg_one]
    simp
  have hmax : IsMaxOn f (Icc 0 1) 1 := by
    intro t ht
    have hcomp := gp_segment hl hμ hSR hr hp ht
    have hopt := hm.2 (t*r) (mul_nonneg ht.1 hr.le)
    rw [← tail_eq,← tail_eq] at hopt
    change f t ≤ f 1
    rw [h1]
    apply le_of_mul_le_mul_right _ hr
    dsimp [f,a]
    nlinarith only [hopt,mul_le_mul_of_nonneg_left hcomp (mul_nonneg ht.1 hr.le)]
  have H : HasDerivAt f ((1+a)^(-1/l-1)*(1+a-a/l)) 1 := by
    have hd := (hasDerivAt_id (1:ℝ)).mul ((((hasDerivAt_id (1:ℝ)).const_mul a).const_add 1).rpow_const
      (p := -1/l) (Or.inl (by dsimp; linarith : (1+a*id 1) ≠ 0)))
    apply hd.congr_deriv
    dsimp; simp only [mul_one,one_mul]
    rw [show (1+a)^(-1/l)=(1+a)^(-1/l-1)*(1+a) by rw [← Real.rpow_add_one hpa.ne']; congr 1; ring]; ring
  have hcone : (0:ℝ)-1 ∈ posTangentConeAt (Icc (0:ℝ) 1) 1 := sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc zero_le_one])
  have hsign := hmax.localize.hasFDerivWithinAt_nonpos H.hasFDerivAt.hasFDerivWithinAt hcone
  have hs : 0 ≤ (1+a)^(-1/l-1)*(1+a-a/l) := by simpa using hsign
  have h' := nonneg_of_mul_nonneg_right hs (Real.rpow_pos_of_pos hpa _)
  have H' := mul_nonneg h' hl.1.le
  rw [sub_mul,div_mul_cancel₀ _ hl.1.ne'] at H'
  dsimp [a] at H'; nlinarith

theorem solution (lam : ℝ) (hl : lam ∈ Ioc (0:ℝ) 1) (μ : Measure ℝ) (hμ : μ ∈ lambdaRegClass lam)
    (r : ℝ) (hr : IsMonopolyReserve μ r) (hr0 : 0 < r) (hp : 0 < sf μ r) :
    (1-lam)*(1/sf μ r)^lam ≤ 1 ∧ ∀ t ∈ Icc (0:ℝ) 1,
    (1+((1/sf μ r)^lam-1)*t)^(-1/lam) ≤ sf μ (t*r) :=
  ⟨gp_cap hl hμ.1 hμ.2.1 hr0 hp hr,fun _ ht => gp_segment hl hμ.1 hμ.2.1 hr0 hp ht⟩
