-- Prove2me | solution 1 for RGGThreshold.rb_74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:06.631636+00:00
-- url     : https://prove2.me/submissions/b8c9e8b9-3439-4f49-8fef-07d31e422061

import Theorems.hex_d1.hex_91.Thm_RGGThreshold_rbt_sep
import Theorems.hex_5a.hex_7c.Thm_RGGThreshold_rbt_qfmgf
import Theorems.hex_cb.hex_fd.Thm_RGGThreshold_rbt_ystats
import Theorems.hex_2a.hex_9a.Thm_RGGThreshold_rbt_moments
import Theorems.hex_32.hex_28.Thm_RGGThreshold_rbt_final

open MeasureTheory

namespace RBT74

open RGGThreshold

lemma sstar_eq {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    Sstar p d H v W x = (∑ i, ∑ j, rbtM p d H v W i j * x i * x j) -
      ∑ i, ∑ j, rbtKap p d H v W i j * x i ^ 2 * x j ^ 2 := by
  set c : Fin n → Fin n → ℝ := fun i j => lamS p d H v.val W i j + qS p d H v i j with hc
  have h1 : ∀ i j, rbtM p d H v W i j * x i * x j =
      (if v < i ∧ i < j then Real.sqrt d / 2 * c i j * x i * x j else 0) +
      (if v < j ∧ j < i then Real.sqrt d / 2 * c j i * x j * x i else 0) := by
    intro i j
    unfold rbtM
    by_cases h1 : v < i ∧ i < j
    · have h2 : ¬ (v < j ∧ j < i) := fun h => lt_asymm h1.2 h.2
      simp only [if_pos h1, if_neg h2, add_zero, hc]; try ring
    · by_cases h2 : v < j ∧ j < i
      · simp only [if_neg h1, if_pos h2, zero_add, hc]; try ring
      · simp only [if_neg h1, if_neg h2, add_zero]; try ring
  have hM : (∑ i, ∑ j, rbtM p d H v W i j * x i * x j) =
      ∑ i, ∑ j, (if v < i ∧ i < j then 2 * (Real.sqrt d / 2 * c i j * x i * x j) else 0) := by
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if v < j ∧ j < i then Real.sqrt d / 2 * c j i * x j * x i
      else 0)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hK : (∑ i, ∑ j, rbtKap p d H v W i j * x i ^ 2 * x j ^ 2) =
      ∑ i, ∑ j, (if v < i ∧ i < j then
        millsLam (alphaS p d H v.val W i j) * (millsLam (alphaS p d H v.val W i j) +
          alphaS p d H v.val W i j) * d / 2 * x i ^ 2 * x j ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold rbtKap; split_ifs <;> ring
  rw [hM, hK, ← Finset.sum_sub_distrib]
  unfold Sstar
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
    simp only [hc]
    have : (Real.sqrt d * (x i * x j)) ^ 2 = d * x i ^ 2 * x j ^ 2 := by
      rw [mul_pow, hs]; ring
    rw [this]; ring
  · ring

lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end RBT74

open RGGThreshold RBT74 in
theorem solution : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∫ u, Real.exp (Sstar p d H v (tW t) (xtr d t v u)) ∂(starLaw n d τ H v t) ≤
      Real.exp (Avert p H v (tW t) + lsumStep p d H v + C * Real.log n ^ B * Rerr n d p) := by
  intro K hK
  obtain ⟨Cq, cq, hCq, hcq, hQF⟩ := rbt_qfmgf
  obtain ⟨Cm, Bm, Nm, hCm, hMom⟩ := rbt_moments K hK
  set C1 : ℝ := max Cm (8 * Cq + 2) with hC1
  have hC1pos : 0 < C1 := lt_of_lt_of_le hCm (le_max_left _ _)
  obtain ⟨Cf, Bf, Nf, hCf, hFin⟩ := rbt_final K hK C1 hC1pos Bm (cq / 2) (by positivity)
  refine ⟨max Cm Cf, max Bm Bf, max (max Nm Nf) 3, lt_of_lt_of_le hCm (le_max_left _ _), ?_⟩
  intro n hn p hp1 hp2 d hd1 hd2 hd3 τ hτ H hH v hv t hproj
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log n := log_ge_one hn3
  have hLpow : ∀ B' : ℕ, B' ≤ max Bm Bf → Real.log n ^ B' ≤ Real.log n ^ (max Bm Bf) :=
    fun B' hB' => pow_le_pow_right₀ hL1 hB'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (0 : ℝ) < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hnr (pow_pos (by linarith) _)) hp1
  have hpB : ∀ B' : ℕ, B' ≤ max Bm Bf → (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B' ≤ p :=
    fun B' hB' => le_trans (mul_le_mul_of_nonneg_left (hLpow B' hB') hnr.le) hp1
  have hdB : ∀ (C' : ℝ) (B' : ℕ), 0 ≤ C' → C' ≤ max Cm Cf → B' ≤ max Bm Bf →
      C' * (n : ℝ) ^ 2 * p * Real.log n ^ B' ≤ d := by
    intro C' B' hC'0 hC' hB'
    refine le_trans ?_ hd1
    have h1 : 0 ≤ (n : ℝ) ^ 2 * p := by positivity
    calc C' * (n : ℝ) ^ 2 * p * Real.log n ^ B' = C' * ((n : ℝ) ^ 2 * p) * Real.log n ^ B' := by ring
      _ ≤ max Cm Cf * ((n : ℝ) ^ 2 * p) * Real.log n ^ (max Bm Bf) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hC' h1) (hLpow B' hB')
            (by positivity) (by positivity)
      _ = _ := by ring
  -- moments
  obtain ⟨hnull, hmom⟩ := hMom n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) p
    (hpB Bm (le_max_left _ _)) hp2 d (hdB Cm Bm hCm.le (le_max_left _ _) (le_max_left _ _))
    hd2 τ hτ H hH v hv t hproj
  -- the factor measures
  set b : ℝ := rbtB d with hb
  have hb0 : 0 ≤ b := by rw [hb]; unfold rbtB; positivity
  set μf : Fin n → Measure ℝ := fun i =>
    if v < i then ProbabilityTheory.cond (sphMarg (d - v.val)) (agreeI τ H v t i)
    else Measure.dirac 0 with hμf
  haveI hμfP : ∀ i, IsProbabilityMeasure (μf i) := by
    intro i
    simp only [hμf]
    split_ifs with h
    · exact ProbabilityTheory.cond_isProbabilityMeasure (hnull i h)
    · infer_instance
  have hstar : starLaw n d τ H v t = Measure.pi μf := rfl
  set g : Fin n → ℝ → ℝ := fun i x =>
    if |x * rres t i v.val| ≤ 10 * Real.sqrt (Real.log d / d) then x * rres t i v.val else 0
    with hg
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    simp only [hg]
    refine Measurable.ite ?_ (measurable_id.mul_const _) measurable_const
    exact measurableSet_le ((measurable_id.mul_const _).abs) measurable_const
  have hgb : ∀ i x, |g i x| ≤ b := by
    intro i x
    simp only [hg, hb, rbtB]
    split_ifs with h
    · exact h
    · simp; positivity
  have hxtr : ∀ u i, xtr d t v u i = g i (u i) := fun u i => rfl
  set ν : Fin n → Measure ℝ := fun i => (μf i).map (g i) with hν
  haveI hνP : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    Measure.isProbabilityMeasure_map (hgm i).aemeasurable
  set φ : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => g i (u i) with hφ
  have hφm : Measurable φ := measurable_pi_lambda _ fun i => (hgm i).comp (measurable_pi_apply i)
  have hmap : (Measure.pi μf).map φ = Measure.pi ν :=
    Measure.pi_map_pi (fun i => (hgm i).aemeasurable)
  haveI : IsProbabilityMeasure (Measure.pi μf) := by infer_instance
  -- transfer integrals
  have htrans : ∀ F : (Fin n → ℝ) → ℝ, Continuous F →
      ∫ u, F (φ u) ∂(Measure.pi μf) = ∫ y, F y ∂(Measure.pi ν) := by
    intro F hF
    rw [← hmap, integral_map hφm.aemeasurable hF.aestronglyMeasurable]
  have hcoord : ∀ (F : ℝ → ℝ), Continuous F → ∀ i,
      ∫ u, F (xtr d t v u i) ∂(starLaw n d τ H v t) = ∫ y, F y ∂(ν i) := by
    intro F hF i
    rw [hstar]
    simp_rw [hxtr]
    simp only [hν]
    rw [integral_map (hgm i).aemeasurable hF.aestronglyMeasurable,
      ← (measurePreserving_eval μf i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (hF.measurable.comp (hgm i)).aestronglyMeasurable]
  set mm : Fin n → ℝ := fun i => ∫ y, y ∂(ν i) with hmm
  set ee : Fin n → ℝ := fun i => ∫ y, y ^ 2 ∂(ν i) with hee
  set ff : Fin n → ℝ := fun i => ∫ y, y ^ 4 ∂(ν i) with hff
  have hνdirac : ∀ i, ¬ v < i → ν i = Measure.dirac 0 := by
    intro i hi
    simp only [hν, hμf, hi, if_false]
    rw [Measure.map_dirac' (hgm i)]
    congr 1
    simp [hg]
  have hzero : ∀ i, ¬ v < i → mm i = 0 ∧ ee i = 0 ∧ ff i = 0 := by
    intro i hi
    simp only [hmm, hee, hff, hνdirac i hi, integral_dirac]
    norm_num
  have hlogd : 1 ≤ Real.log d := by
    have h3 : (3 : ℝ) ≤ d := by
      have : (n : ℝ) ^ (12 / 5 : ℝ) ≥ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      rw [Real.rpow_one] at this
      have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hLd : 1 ≤ Real.log d ^ Bm := one_le_pow₀ hlogd
  have hmom1 : ∀ i, v < i → |mm i - (lam p H v i / Real.sqrt d +
      lam p H v i * (zp p - lam p H v i) * ipUpTo v.val (tW t) i v)| ≤
      C1 * Real.log n ^ Bm * Real.log d ^ Bm * n / (d * Real.sqrt d) := by
    intro i hi
    have := (hmom i hi).1
    have hc1 := hcoord (fun y : ℝ => y) continuous_id i
    try simp only at hc1
    rw [hc1] at this
    refine le_trans this ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : Cm ≤ C1 := le_max_left _ _
    have h0 : 0 ≤ Real.log n ^ Bm * Real.log d ^ Bm * n := by positivity
    calc Cm * Real.log n ^ Bm * Real.log d ^ Bm * n = Cm * (Real.log n ^ Bm * Real.log d ^ Bm * n) := by ring
      _ ≤ C1 * (Real.log n ^ Bm * Real.log d ^ Bm * n) := mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  have hmom2 : ∀ i, v < i → |ee i - (1 + zp p * lam p H v i) / d| ≤
      C1 * Real.log n ^ Bm * Real.log d ^ Bm * Real.sqrt n / (d * Real.sqrt d) := by
    intro i hi
    have := (hmom i hi).2.1
    have hc1 := hcoord (fun y : ℝ => y ^ 2) (continuous_pow 2) i
    try simp only at hc1
    rw [hc1] at this
    refine le_trans this ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : Cm ≤ C1 := le_max_left _ _
    have h0 : 0 ≤ Real.log n ^ Bm * Real.log d ^ Bm * Real.sqrt n := by positivity
    calc Cm * Real.log n ^ Bm * Real.log d ^ Bm * Real.sqrt n
        = Cm * (Real.log n ^ Bm * Real.log d ^ Bm * Real.sqrt n) := by ring
      _ ≤ C1 * (Real.log n ^ Bm * Real.log d ^ Bm * Real.sqrt n) := mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  have hmom3 : ∀ i, v < i → 0 ≤ ff i ∧ ff i ≤ C1 * Real.log n ^ Bm / (d : ℝ) ^ 2 := by
    intro i hi
    refine ⟨integral_nonneg fun y => by positivity, ?_⟩
    have := (hmom i hi).2.2
    have hc1 := hcoord (fun y : ℝ => y ^ 4) (continuous_pow 4) i
    try simp only at hc1
    rw [hc1] at this
    refine le_trans this ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- final calculation
  obtain ⟨hκ0, R, Aa, hR, hAa, hδ1, hlog4, hfinal⟩ := hFin n
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) p
    (hpB Bf (le_max_right _ _)) hp2 d (hdB Cf Bf hCf.le (le_max_right _ _) (le_max_right _ _))
    hd2 hd3 H hH v hv (tW t) hproj mm ee ff hzero hmom1 hmom2 hmom3
  set M := rbtM p d H v (tW t) with hMdef
  set κ := rbtKap p d H v (tW t) with hκdef
  have hMsymm : ∀ i j, M i j = M j i := by
    intro i j
    simp only [hMdef, rbtM]
    by_cases h1 : v < i ∧ i < j
    · have h2 : ¬ (v < j ∧ j < i) := fun h => lt_asymm h1.2 h.2
      simp [h1, h2]
    · by_cases h2 : v < j ∧ j < i
      · simp [h1, h2]
      · simp [h1, h2]
  have hMdiag : ∀ i, M i i = 0 := by intro i; simp [hMdef, rbtM]
  have hκdiag : ∀ i, κ i i = 0 := by intro i; simp [hκdef, rbtKap]
  have hbae : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b := by
    intro i
    rw [hν, ae_map_iff (hgm i).aemeasurable (measurableSet_le continuous_abs.measurable
      measurable_const)]
    exact Filter.Eventually.of_forall fun x => hgb i x
  have hR0 : 0 ≤ R := by
    have := hR v
    exact le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _) this
  have hAa0 : 0 ≤ Aa := le_trans (abs_nonneg _) (hAa v)
  set δ1 := b ^ 2 * R + b * Aa with hδ1def
  set δ2 := qfDelta2 M mm b with hδ2def
  have hδ10 : 0 ≤ δ1 := by positivity
  have hδ20 : 0 ≤ δ2 := by simp only [hδ2def, qfDelta2]; positivity
  -- QF for M
  obtain ⟨hEX, hQ1⟩ := hQF n ν hνP b hbae M hMsymm hMdiag R Aa hR hAa
    (le_trans hδ1 (by linarith))
  -- QF for 2M
  have h2sym : ∀ i j, (2 * M i j) = 2 * M j i := fun i j => by rw [hMsymm]
  have h2diag : ∀ i, 2 * M i i = 0 := fun i => by rw [hMdiag]; ring
  have h2R : ∀ i, ∑ j, |2 * M i j| ≤ 2 * R := by
    intro i
    have : ∑ j, |2 * M i j| = 2 * ∑ j, |M i j| := by
      rw [Finset.mul_sum]; congr 1; ext j; rw [abs_mul]; norm_num
    rw [this]; linarith [hR i]
  have hsum2 : ∀ i, ∑ j, 2 * M i j * mm j = 2 * ∑ j, M i j * mm j := by
    intro i; rw [Finset.mul_sum]; congr 1; ext j; ring
  have h2A : ∀ i, |∑ j, 2 * M i j * ∫ y, y ∂(ν j)| ≤ 2 * Aa := by
    intro i
    have := hsum2 i
    simp only [hmm] at this
    rw [this, abs_mul]; norm_num; exact hAa i
  obtain ⟨-, hQ2⟩ := hQF n ν hνP b hbae (fun i j => 2 * M i j) h2sym h2diag (2 * R) (2 * Aa)
    h2R h2A (by linarith only [hδ1, hδ1def, show b ^ 2 * (2 * R) + b * (2 * Aa) = 2 * (b ^ 2 * R + b * Aa) by ring])
  -- simplify hQ2's exponent
  have hQ2' : ∫ y, Real.exp (2 * ∑ i, ∑ j, M i j * y i * y j) ∂(Measure.pi ν) ≤
      Real.exp (2 * qfMean M mm + 4 * qfHalfVar M mm ee + 8 * Cq * δ1 * δ2) := by
    have hl : ∀ y : Fin n → ℝ, 2 * ∑ i, ∑ j, M i j * y i * y j =
        ∑ i, ∑ j, 2 * M i j * y i * y j := by
      intro y; rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
    simp_rw [hl]
    refine le_trans hQ2 (le_of_eq ?_)
    congr 1
    have hs : ∀ i, (∑ j, 2 * M i j * ∫ y, y ∂(ν j)) = 2 * ∑ j, M i j * mm j := hsum2
    simp only [hs]
    simp only [qfMean, qfHalfVar, hδ2def, qfDelta2, hδ1def, hmm, hee]
    have e1 : ∑ i, ∑ j, 2 * M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) =
        2 * ∑ i, ∑ j, M i j * (∫ y, y ∂(ν i)) * (∫ y, y ∂(ν j)) := by
      rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
    have e2 : ∑ i, (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) *
        (2 * ∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 =
        4 * ∑ i, (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) * (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    have e3 : ∑ i, ∑ j, (2 * M i j) ^ 2 * (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) *
        (∫ y, y ^ 2 ∂(ν j) - (∫ y, y ∂(ν j)) ^ 2) =
        4 * ∑ i, ∑ j, M i j ^ 2 * (∫ y, y ^ 2 ∂(ν i) - (∫ y, y ∂(ν i)) ^ 2) *
          (∫ y, y ^ 2 ∂(ν j) - (∫ y, y ∂(ν j)) ^ 2) := by
      rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
    have e4 : ∑ i, ∑ j, (2 * M i j) ^ 2 = 4 * ∑ i, ∑ j, M i j ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
    have e5 : ∑ i, (2 * ∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 =
        4 * ∑ i, (∑ j, M i j * ∫ y, y ∂(ν j)) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [e1, e2, e3, e4, e5]; ring
  -- functions X, Y
  set Xf : (Fin n → ℝ) → ℝ := fun y => ∑ i, ∑ j, M i j * y i * y j with hXf
  set Yf : (Fin n → ℝ) → ℝ := fun y => ∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 with hYf
  have hXc : Continuous Xf := by simp only [hXf]; fun_prop
  have hYc : Continuous Yf := by simp only [hYf]; fun_prop
  have hφb : ∀ u i, |φ u i| ≤ b := fun u i => hgb i (u i)
  -- integrals
  have hEXμ : ∫ u, Xf (φ u) ∂(Measure.pi μf) = qfMean M mm := by
    rw [htrans Xf hXc]; exact hEX
  obtain ⟨hEY, hVY⟩ := rbt_ystats n ν hνP b hbae κ hκdiag
  have hEYμ : ∫ u, Yf (φ u) ∂(Measure.pi μf) = qfMeanY κ ee := by
    rw [htrans Yf hYc]; exact hEY
  have hVYμ : ∫ u, (Yf (φ u) - ∫ u', Yf (φ u') ∂(Measure.pi μf)) ^ 2 ∂(Measure.pi μf) ≤
      qfVarY κ ee ff := by
    rw [hEYμ, htrans (fun y => (Yf y - qfMeanY κ ee) ^ 2) (by fun_prop)]
    exact hVY
  have hEexpX : ∫ u, Real.exp (Xf (φ u)) ∂(Measure.pi μf) ≤
      Real.exp (qfMean M mm + qfHalfVar M mm ee + Cq * δ1 * δ2) := by
    rw [htrans (fun y => Real.exp (Xf y)) (by fun_prop)]
    refine le_trans hQ1 (le_of_eq ?_)
    rfl
  -- K bound
  have hKb : ∫ u, Real.exp (2 * (Xf (φ u) - ∫ u', Xf (φ u') ∂(Measure.pi μf))) ∂(Measure.pi μf) ≤ 4 := by
    rw [hEXμ]
    have : ∀ u, Real.exp (2 * (Xf (φ u) - qfMean M mm)) =
        Real.exp (-(2 * qfMean M mm)) * Real.exp (2 * Xf (φ u)) := by
      intro u; rw [← Real.exp_add]; congr 1; ring
    simp_rw [this]
    rw [integral_const_mul, htrans (fun y => Real.exp (2 * Xf y)) (by fun_prop)]
    have h1 := mul_le_mul_of_nonneg_left hQ2' (le_of_lt (Real.exp_pos (-(2 * qfMean M mm))))
    refine le_trans h1 ?_
    rw [← Real.exp_add]
    refine le_trans ?_ (le_of_eq (Real.exp_log (by norm_num : (0 : ℝ) < 4)))
    apply Real.exp_le_exp.mpr
    have hC8 : 8 * Cq ≤ C1 := le_trans (by linarith) (le_max_right _ _)
    have : 8 * Cq * δ1 * δ2 ≤ C1 * δ1 * δ2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC8 hδ10) hδ20
    linarith only [this, hlog4]
  -- separation
  have hsep := rbt_sep (Measure.pi μf) (fun u => Xf (φ u)) (fun u => Yf (φ u))
    (hXc.measurable.comp hφm) (hYc.measurable.comp hφm)
    (b ^ 2 * ∑ i, ∑ j, |M i j|) (b ^ 4 * ∑ i, ∑ j, κ i j) 4
    (by
      intro u
      simp only [hXf]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      have h1 := hφb u i; have h2 := hφb u j
      have : |φ u i| * |φ u j| ≤ b ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hb0
      calc |M i j| * |φ u i| * |φ u j| = |M i j| * (|φ u i| * |φ u j|) := by ring
        _ ≤ |M i j| * b ^ 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring)
    (by
      intro u
      simp only [hYf]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        have := hκ0 i j; positivity)
    (by
      intro u
      simp only [hYf]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : φ u i ^ 2 ≤ b ^ 2 := by
        have := hφb u i; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : φ u j ^ 2 ≤ b ^ 2 := by
        have := hφb u j; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have := hκ0 i j
      have h3 : φ u i ^ 2 * φ u j ^ 2 ≤ b ^ 4 := by
        calc φ u i ^ 2 * φ u j ^ 2 ≤ b ^ 2 * b ^ 2 :=
              mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
          _ = b ^ 4 := by ring
      calc κ i j * φ u i ^ 2 * φ u j ^ 2 = κ i j * (φ u i ^ 2 * φ u j ^ 2) := by ring
        _ ≤ κ i j * b ^ 4 := mul_le_mul_of_nonneg_left h3 this
        _ = _ := by ring)
    hKb
  -- assemble
  have hS : ∀ u, Sstar p d H v (tW t) (xtr d t v u) = Xf (φ u) - Yf (φ u) := by
    intro u
    rw [sstar_eq]
    rfl
  rw [hstar]
  simp_rw [hS]
  refine le_trans hsep ?_
  rw [hEYμ]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  have hV : Real.sqrt (∫ u, (Yf (φ u) - qfMeanY κ ee) ^ 2 ∂(Measure.pi μf)) ≤
      Real.sqrt (qfVarY κ ee ff) := Real.sqrt_le_sqrt (by rw [hEYμ] at hVYμ; exact hVYμ)
  have hexpX := hEexpX
  calc (∫ u, Real.exp (Xf (φ u)) ∂(Measure.pi μf)) *
        Real.exp (-qfMeanY κ ee + 2 * Real.sqrt (∫ u, (Yf (φ u) -
          qfMeanY κ ee) ^ 2 ∂(Measure.pi μf)) +
          (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2)
      ≤ Real.exp (qfMean M mm + qfHalfVar M mm ee + Cq * δ1 * δ2) *
        Real.exp (-qfMeanY κ ee + 2 * Real.sqrt (qfVarY κ ee ff) +
          (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2) := by
        apply mul_le_mul hexpX _ (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        apply Real.exp_le_exp.mpr; linarith
    _ = Real.exp (qfMean M mm + qfHalfVar M mm ee + Cq * δ1 * δ2 +
          (-qfMeanY κ ee + 2 * Real.sqrt (qfVarY κ ee ff) + (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2)) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (Avert p H v (tW t) + lsumStep p d H v + Cf * Real.log n ^ Bf * Rerr n d p) := by
        apply Real.exp_le_exp.mpr
        refine le_trans ?_ hfinal
        have hCqC1 : Cq ≤ C1 := le_trans (by linarith) (le_max_right _ _)
        have h2C1 : 2 ≤ C1 := le_trans (by linarith) (le_max_right _ _)
        have hsq0 : 0 ≤ Real.sqrt (qfVarY κ ee ff) := Real.sqrt_nonneg _
        have hY0 : 0 ≤ (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2 := sq_nonneg _
        have hdd : 0 ≤ δ1 * δ2 := mul_nonneg hδ10 hδ20
        have e1 : Cq * δ1 * δ2 ≤ C1 * (δ1 * δ2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCqC1 hdd
        have e2 : 2 * Real.sqrt (qfVarY κ ee ff) ≤ C1 * Real.sqrt (qfVarY κ ee ff) :=
          mul_le_mul_of_nonneg_right h2C1 hsq0
        have e3 : (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2 ≤ C1 * (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2 :=
          le_mul_of_one_le_left hY0 (by linarith only [h2C1])
        have e4 : C1 * (δ1 * δ2 + Real.sqrt (qfVarY κ ee ff) + (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2) =
            C1 * (δ1 * δ2) + C1 * Real.sqrt (qfVarY κ ee ff) +
              C1 * (b ^ 4 * ∑ i, ∑ j, κ i j) ^ 2 := by ring
        linarith only [e1, e2, e3, e4]
    _ ≤ Real.exp (Avert p H v (tW t) + lsumStep p d H v +
          max Cm Cf * Real.log n ^ (max Bm Bf) * Rerr n d p) := by
        apply Real.exp_le_exp.mpr
        have hR0' : 0 ≤ Rerr n d p := by unfold Rerr; positivity
        have h1 : Cf * Real.log n ^ Bf ≤ max Cm Cf * Real.log n ^ (max Bm Bf) :=
          mul_le_mul (le_max_right _ _) (hLpow Bf (le_max_right _ _)) (by positivity)
            (le_trans hCf.le (le_max_right _ _))
        have h2 := mul_le_mul_of_nonneg_right h1 hR0'
        linarith only [h2]
