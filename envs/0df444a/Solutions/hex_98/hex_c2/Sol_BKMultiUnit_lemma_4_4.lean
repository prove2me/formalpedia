-- Prove2me | solution 1 for BKMultiUnit.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:22:09.903525+00:00
-- url     : https://prove2.me/submissions/e2b8b173-075e-479f-b4d9-326b5042a7c3

import Theorems.hex_55.hex_5e.Thm_binomial_upper_tail_eq_incomplete_beta
import Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw
import Definitions.hex_10.hex_4a.Def_BKMultiUnit_revenueCurve
import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
import Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law
import Theorems.hex_70.hex_a5.Thm_BKMultiUnit_balanced_reserve_revenue
import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_6a.hex_1c.Def_BKMultiUnit_IsMonopolyReserve
import Definitions.hex_47.hex_d9.Def_BKMultiUnit_kthHighest
import Mathlib

open MeasureTheory Set
open scoped ENNReal

open Classical in
private noncomputable def success {N : ℕ} (A : Set ℝ) (v : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => v i ∈ A

private lemma success_fiber {N : ℕ} (A : Set ℝ) (S : Finset (Fin N)) :
    success A ⁻¹' {S} = univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
  classical
  ext v
  simp only [mem_preimage,mem_singleton_iff,mem_univ_pi,success,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> intro h i <;> specialize h i <;> by_cases hi : i ∈ S <;> simpa [hi] using h

private lemma meas_fiber {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (S : Finset (Fin N)) :
    MeasurableSet (success A ⁻¹' {S}) := by
  rw [success_fiber]
  exact MeasurableSet.univ_pi fun i => by split <;> simp_all

private lemma card_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (N k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin N => μ) {v | (success A v).card = k} =
      (N.choose k : ℝ≥0∞)*(μ A)^k*(μ Aᶜ)^(N-k) := by
  classical
  let P := Measure.pi (fun _ : Fin N => μ)
  have rect (S : Finset (Fin N)) : P (success A ⁻¹' {S}) = (μ A)^S.card*(μ Aᶜ)^(N-S.card) := by
    rw [success_fiber, show P = _ from rfl,Measure.pi_pi]
    simp only [apply_ite μ,Finset.prod_ite]
    simp [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  have eqs : {v : Fin N → ℝ | (success A v).card = k} =
      success A ⁻¹' ↑(Finset.univ.powersetCard k : Finset (Finset (Fin N))) := by ext v; simp
  rw [eqs, ← sum_measure_preimage_singleton _ (fun s _ => meas_fiber hA s)]
  change ∑ s ∈ Finset.univ.powersetCard k, P (success A ⁻¹' {s}) = _
  simp_rw [rect]
  rw [Finset.sum_congr rfl (g := fun _ => (μ A)^k*(μ Aᶜ)^(N-k)) (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2])]
  simp [mul_assoc]

private lemma count_event (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (I : Finset ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin N => μ) {v | (success A v).card ∈ I} =
      ∑ k ∈ I, (N.choose k : ℝ≥0∞)*(μ A)^k*(μ Aᶜ)^(N-k) := by
  classical
  change Measure.pi (fun _ : Fin N => μ) ((fun v => (success A v).card) ⁻¹' (I : Set ℕ)) = _
  rw [← sum_measure_preimage_singleton]
  · exact Finset.sum_congr rfl fun k _ => card_law μ N k hA
  · intro k _
    have he : (fun v : Fin N → ℝ => (success A v).card) ⁻¹' {k} =
        ⋃ s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin N))), success A ⁻¹' {s} := by
      ext v; simp
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber hA s)

open BKMultiUnit

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne

private lemma kth_ge_iff {N : ℕ} {k : ℕ} (hk : 0 < k) (v : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    x ≤ (kthHighest k v).toReal ↔ k ≤ (success (Ici x) v).card := by
  classical
  rw [← ENNReal.ofReal_le_iff_le_toReal (kth_finite k v),kthHighest,Finset.le_sup_iff (ENNReal.ofReal_pos.mpr hx)]
  constructor
  · rintro ⟨i,hi,hh⟩
    have hv : x ≤ v i := (ENNReal.ofReal_le_ofReal_iff'.mp hh).resolve_right hx.not_ge
    refine (Finset.mem_filter.mp hi).2.trans (Finset.card_le_card ?_)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.trans (Finset.mem_filter.mp hj).2⟩
  · intro H
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (success (Ici x) v) v
      (Finset.card_pos.mp (hk.trans_le H))
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.trans (Finset.card_le_card ?_)⟩,?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin j hj⟩
    · exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hi).2

private lemma kth_meas {N k : ℕ} (hk : 0 < k) : Measurable (fun v : Fin N → ℝ => (kthHighest k v).toReal) := by
  classical
  apply measurable_of_Ici
  intro x
  by_cases hx : 0 < x
  · have he : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x =
        ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin N) => k ≤ s.card), success (Ici x) ⁻¹' {s} := by
      ext v
      simp [kth_ge_iff hk v hx]
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber measurableSet_Ici s)
  · have : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x = univ :=
      eq_univ_iff_forall.mpr fun _ => (le_of_not_gt hx).trans ENNReal.toReal_nonneg
    rw [this]; exact MeasurableSet.univ

open MatrixCompletion

private lemma converted_count (μ : Measure ℝ) [IsProbabilityMeasure μ] (N m : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin N => μ) {v | m < (success A v).card} =
    ENNReal.ofReal (∑ k ∈ Finset.Ioo m (N+1), binomialCardinalityProb N k (μ A).toReal) := by
  classical
  have hb (v : Fin N → ℝ) : (success A v).card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ (success A v))
  have he : {v : Fin N → ℝ | m < (success A v).card} = {v | (success A v).card ∈ Finset.Ioo m (N+1)} := by
    ext v; simp [hb v]
  rw [he,count_event μ N _ hA]
  have hc : 1-(μ A).toReal = (μ Aᶜ).toReal := by
    rw [measure_compl hA (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    simp
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [binomialCardinalityProb,hc]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    simp [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro k _
    dsimp [binomialCardinalityProb]
    rw [hc]
    positivity

private lemma stat_cdf {N m : ℕ} (hm : m < N) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    orderStatLaw (m+1) N (Iic z) =
      ENNReal.ofReal (∑ k ∈ Finset.Ioo m (N+1), binomialCardinalityProb N k z) := by
  rw [binomial_upper_tail_eq_incomplete_beta N m hm z,orderStatLaw,if_pos (show m+1 ≤ N from hm),withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic z ∩ Icc (0:ℝ) 1 = Icc 0 z := by ext x; simp; grind [hz.2]
  rw [hs,intervalIntegral.integral_of_le hz.1,← integral_Icc_eq_integral_Ioc]
  let f (x : ℝ) := (N:ℝ) * ((N-1).choose m:ℝ) * x^m*(1-x)^(N-1-m)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he (x : ℝ) : orderStatDensity (m+1) N x = f x := by
    simp [f,orderStatDensity,show N-(m+1)=N-1-m by omega]; ring
  simp_rw [he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact isCompact_Icc)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro x hx
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr (hx.2.trans hz.2)
  dsimp [f]; positivity

private lemma cmono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (cdfLeft μ) :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h))

private lemma cap (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) :
    BddAbove {v : ℝ | cdfLeft μ v ≤ 1 - q} := by
  have h : ∃ x : ℝ, 1 - q < cdfLeft μ x := by
    by_contra! hh
    have hmono : Monotone (Iio : ℝ → Set ℝ) := fun _ _ => Iio_subset_Iio
    have hsup := hmono.measure_iUnion (μ := μ)
    rw [iUnion_Iio,measure_univ] at hsup
    have H : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1-q) := by
      rw [hsup]
      exact iSup_le fun x => by
        simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hh x)
    simpa using (ENNReal.ofReal_lt_one.mpr (by linarith : 1-q < 1)).not_ge H
  obtain ⟨x,hx⟩ := h
  exact ⟨x, fun v hv => le_of_not_gt fun h => hx.not_ge ((cmono μ h.le).trans hv)⟩

private lemma zeroMem {μ : Measure ℝ} (h : IsValueDist μ) {q : ℝ} (hq : q ≤ 1) :
    (0 : ℝ) ∈ {v : ℝ | cdfLeft μ v ≤ 1-q} := by
  simpa [cdfLeft,h.2] using sub_nonneg.mpr hq

private lemma qadj {μ : Measure ℝ} (hμ : IsValueDist μ) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (v : ℝ) :
    v ≤ upperQuantile μ q ↔ q ≤ (μ (Ici v)).toReal := by
  let _ := hμ.1
  have htail : (μ (Ici v)).toReal = 1 - cdfLeft μ v := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  rw [htail,le_sub_comm]
  constructor
  · intro hv
    have H (x : Iio v) : cdfLeft μ x ≤ 1-q := by
      by_contra! hh
      have : upperQuantile μ q ≤ x := csSup_le ⟨0,zeroMem hμ hq.2⟩ fun y hy =>
        le_of_not_gt fun hyx => hh.not_ge ((cmono μ hyx.le).trans hy)
      exact x.2.not_ge (hv.trans this)
    have hm : Monotone (fun x : Iio v => Iio (x : ℝ)) := fun _ _ h => Iio_subset_Iio h
    have hu : (⋃ x : Iio v, Iio (x : ℝ)) = Iio v := by
      ext y; simp only [mem_iUnion,mem_Iio]
      exact ⟨fun ⟨x,hx⟩ => hx.trans x.2, fun hy => by
        obtain ⟨x,hx,hx'⟩ := exists_between hy
        exact ⟨⟨x,hx'⟩,hx⟩⟩
    apply (ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hq.2) ?_)
    rw [← hu,hm.measure_iUnion]
    exact iSup_le fun x => by
      simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (H x)
  · intro hv
    exact le_csSup (cap μ hq.1) hv

private noncomputable def valueAt (μ : Measure ℝ) (q : ℝ) :=
  if q ∈ Ioc (0:ℝ) 1 then upperQuantile μ q else 0

private lemma valueAt_nonneg {μ : Measure ℝ} (hμ : IsValueDist μ) (q : ℝ) : 0 ≤ valueAt μ q := by
  let _ := hμ.1
  unfold valueAt
  split_ifs with h
  · exact le_csSup (cap μ h.1) (zeroMem hμ h.2)
  · exact le_rfl

private lemma valueAt_meas {μ : Measure ℝ} (hμ : IsValueDist μ) : Measurable (valueAt μ) := by
  apply measurable_of_Ici
  intro v
  by_cases hv : 0 < v
  · have H : (valueAt μ) ⁻¹' Ici v = Ioc 0 1 ∩ Iic (μ (Ici v)).toReal := by
      ext x
      by_cases hx : x ∈ Ioc (0:ℝ) 1
      · simp [valueAt,hx,hx.1,hx.2,qadj hμ hx]
      · simp [valueAt,hx,hv.not_ge]; exact fun h h' => False.elim (hx ⟨h,h'⟩)
    rw [H]; exact measurableSet_Ioc.inter measurableSet_Iic
  · rw [eq_univ_iff_forall.mpr (show ∀ q, q ∈ (valueAt μ) ⁻¹' Ici v from fun q => (le_of_not_gt hv).trans (valueAt_nonneg hμ q))]
    exact MeasurableSet.univ

private lemma stat_ae {N m : ℕ} (hm : m < N) : ∀ᵐ q ∂orderStatLaw (m+1) N, q ∈ Ioc (0:ℝ) 1 := by
  rw [orderStatLaw,if_pos (show m+1 ≤ N from hm)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h : ∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1), q ≠ 0 := by apply ae_restrict_of_ae; simp [ae_iff]
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx hI
  exact ⟨lt_of_le_of_ne hI.1 hx.symm,hI.2⟩

private lemma stat_prob {N m : ℕ} (hm : m < N) : IsProbabilityMeasure (orderStatLaw (m+1) N) := by
  constructor
  have h : (univ : Set ℝ) =ᵐ[orderStatLaw (m+1) N] Iic 1 :=
    (stat_ae hm).mono fun x hx => propext ⟨fun _ => hx.2,fun _ => mem_univ x⟩
  rw [measure_congr h,stat_cdf hm (right_mem_Icc.mpr zero_le_one)]
  have H := converted_count (Measure.dirac (0:ℝ)) N m MeasurableSet.univ
  simpa [success,hm] using H.symm

private lemma shift_density {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) (x : ℝ) :
    m * orderStatDensity (m+1) n x = (n:ℝ) * orderStatDensity m (n-1) x * x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have H := Nat.add_one_mul_choose_eq j i
  have Hr : ((j:ℝ)+1) * (j.choose i:ℝ) = ((j+1).choose (i+1):ℝ)*((i:ℝ)+1) := by exact_mod_cast H
  simp only [orderStatDensity,Nat.succ_sub_one,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
  rw [show j.succ.succ-(i.succ+1)=j.succ-i.succ by omega]
  generalize (1-x)^(j.succ-i.succ) = a
  linear_combination (norm := ring_nf) -((j:ℝ)+1+1)*a*x^i*x*Hr

private lemma shift {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) (f : ℝ → ℝ≥0∞) :
    (m:ℝ≥0∞)*(∫⁻ x, f x ∂orderStatLaw (m+1) n) =
    n*(∫⁻ x, ENNReal.ofReal x * f x ∂orderStatLaw m (n-1)) := by
  simp only [orderStatLaw,if_pos (show m+1 ≤ n from hn),if_pos (show m ≤ n-1 by omega)]
  have hmeas (a b : ℕ) : Measurable (fun q => ENNReal.ofReal (orderStatDensity a b q)) := by
    dsimp [orderStatDensity]; fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (hmeas _ _) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (hmeas _ _) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← lintegral_const_mul' _ _ (by simp : (m:ℝ≥0∞) ≠ ⊤), ← lintegral_const_mul' _ _ (by simp : (n:ℝ≥0∞) ≠ ⊤)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hd : 0 ≤ orderStatDensity m (n-1) x := by
    dsimp [orderStatDensity]; have := sub_nonneg.mpr hx.2; have := hx.1; positivity
  have h := congrArg ENNReal.ofReal (shift_density hm hn x)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hd),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  simpa only [Pi.mul_apply,← mul_assoc] using congrArg (· * f x) h

private lemma transfer {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) {μ : Measure ℝ} (hμ : IsValueDist μ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (m:ℝ≥0∞)*(∫⁻ v : Fin n → ℝ, f (kthHighest (m+1) v).toReal ∂Measure.pi (fun _ => μ)) =
      n*(∫⁻ q, ENNReal.ofReal q * f (upperQuantile μ q) ∂orderStatLaw m (n-1)) := by
  rw [order_statistic_quantile_law (by omega) hn μ hμ f hf,shift hm hn]

private lemma vcg_id {μ : Measure ℝ} (hμ : IsValueDist μ) {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) :
    revVCG m n μ = (n:ℝ≥0∞)*∫⁻ q, revenueCurve μ q ∂orderStatLaw m (n-1) := by
  have H := transfer hm hn hμ ENNReal.ofReal ENNReal.measurable_ofReal
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at H
  rw [revVCG,lintegral_const_mul' _ _ (by simp),H]
  congr 1
  apply lintegral_congr_ae
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  filter_upwards [stat_ae (show i < n-1 by omega)] with q hq
  rw [revenueCurve,if_pos (show 0 < q ∧ q ≤ 1 from hq),ENNReal.ofReal_mul hq.1.le]

private lemma tail_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (v : ℝ) :
    (μ (Ici v)).toReal = 1 - cdfLeft μ v := by
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

open scoped Topology in
private lemma reserve_curve {μ : Measure ℝ} (hμ : IsValueDist μ) {r : ℝ} (hr : IsMonopolyReserve μ r) :
    revenueCurve μ (μ (Ici r)).toReal = ENNReal.ofReal (r * (μ (Ici r)).toReal) := by
  let _ := hμ.1
  let ρ := (μ (Ici r)).toReal
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
  have bound (q : ℝ) (hq : q ∈ Ioc (0:ℝ) 1) : q * upperQuantile μ q ≤ r * ρ := by
    rw [mul_comm,← le_div_iff₀ hq.1]
    apply csSup_le ⟨0,zeroMem hμ hq.2⟩
    intro p hp
    apply (le_div_iff₀ hq.1).mpr
    by_cases hp0 : 0 ≤ p
    · exact (mul_le_mul_of_nonneg_left (by change cdfLeft μ p ≤ 1-q at hp; linarith : q ≤ 1-cdfLeft μ p) hp0).trans
        (by simpa [ρ,tail_eq] using hr.2 p hp0)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp0) hq.1.le).trans (mul_nonneg hr.1 hρ0)
  change revenueCurve μ ρ = _
  by_cases hρ : 0 < ρ
  · rw [revenueCurve,if_pos ⟨hρ,hρ1⟩]
    apply congrArg ENNReal.ofReal
    exact le_antisymm (bound ρ ⟨hρ,hρ1⟩) (by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left ((qadj hμ ⟨hρ,hρ1⟩ r).mpr le_rfl) hρ.le)
  · have hz : ρ = 0 := le_antisymm (le_of_not_gt hρ) hρ0
    change revenueCurve μ ρ = ENNReal.ofReal (r * ρ)
    rw [hz,mul_zero,ENNReal.ofReal_zero]
    simp only [revenueCurve,lt_self_iff_false,false_and,if_false,if_true]
    have he : (fun x : ℝ => ENNReal.ofReal (x * upperQuantile μ x)) =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin, (show Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with q hq hq'
      exact ENNReal.ofReal_eq_zero.mpr (by simpa [hz] using bound q ⟨hq,le_of_lt hq'⟩)
    rw [Filter.limsup_congr he,Filter.limsup_const]

private lemma meas_card_eq {N k : ℕ} {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {v : Fin N → ℝ | (success A v).card = k} := by
  classical
  have he : {v : Fin N → ℝ | (success A v).card = k} =
        ⋃ s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin N))), success A ⁻¹' {s} := by
    ext v; simp
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber hA s)

private lemma small_count {N m : ℕ} (hm : 1 ≤ m) (hn : m < N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ v : Fin N → ℝ, if (success A v).card ≤ m then ((success A v).card : ℝ≥0∞) else 0 ∂Measure.pi (fun _ => μ)) =
    N * μ A * (orderStatLaw m (N-1)) (Ioi (μ A).toReal) := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let P := Measure.pi (fun _ : Fin (n+1) => μ)
  have he (v : Fin (n+1) → ℝ) : (if (success A v).card ≤ i+1 then ((success A v).card : ℝ≥0∞) else 0) =
      ∑ k ∈ Finset.range (i+1+1), {w : Fin (n+1) → ℝ | (success A w).card = k}.indicator (fun _ => (k:ℝ≥0∞)) v := by
    simp [Set.indicator,Finset.sum_ite_eq, Nat.lt_succ_iff]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun k _ => measurable_const.indicator (meas_card_eq hA))]
  simp_rw [lintegral_indicator (meas_card_eq hA),setLIntegral_const,card_law μ _ _ hA]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.succ_sub_one]
  have hb (k : ℕ) : ((k+1:ℕ):ℝ≥0∞) * (((n+1).choose (k+1):ℝ≥0∞)*(μ A)^(k+1)*(μ Aᶜ)^(n+1-(k+1))) =
      ((n+1:ℕ):ℝ≥0∞) * μ A * ((n.choose k:ℝ≥0∞)*(μ A)^k*(μ Aᶜ)^(n-k)) := by
    rw [Nat.add_sub_add_right,pow_succ]
    have hc : ((n+1:ℕ):ℝ≥0∞)*(n.choose k:ℝ≥0∞) =
        ((n+1).choose (k+1):ℝ≥0∞)*((k+1:ℕ):ℝ≥0∞) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
    calc
      _ = (((n+1).choose (k+1):ℝ≥0∞)*((k+1:ℕ):ℝ≥0∞)) * ((μ A)^k*μ A*(μ Aᶜ)^(n-k)) := by ac_rfl
      _ = _ := by rw [← hc]; ac_rfl
  simp_rw [hb]
  rw [← Finset.mul_sum,← count_event μ n _ hA]
  congr 1
  let Q := Measure.pi (fun _ : Fin n => μ)
  let ν := orderStatLaw (i+1) n
  haveI : IsProbabilityMeasure ν := stat_prob (by omega)
  have hz : (μ A).toReal ∈ Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := A)))⟩
  have hc : Q {v | i < (success A v).card} = ν (Iic (μ A).toReal) :=
    (converted_count μ n i hA).trans (stat_cdf (by omega : i < n) hz).symm
  have Hlow : {v : Fin n → ℝ | (success A v).card ∈ Finset.range (i+1)} = {v | i < (success A v).card}ᶜ := by ext; simp [Nat.lt_succ_iff]
  have hMeas : MeasurableSet {v : Fin n → ℝ | i < (success A v).card} := by
    have he : {v : Fin n → ℝ | i < (success A v).card} = ⋃ k ∈ Ioi i, {v | (success A v).card = k} := by ext; simp
    rw [he]; exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => meas_card_eq hA
  change Q _ = ν _
  rw [Hlow,← compl_Iic,measure_compl hMeas (measure_ne_top _ _),measure_compl measurableSet_Iic (measure_ne_top _ _),hc,measure_univ,measure_univ]

private lemma opt_id {μ : Measure ℝ} (hμ : IsValueDist μ) {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) {r : ℝ} (hr : IsMonopolyReserve μ r) :
    revOPTWith m n μ r = (n:ℝ≥0∞)*∫⁻ q, revenueCurve μ (min q (1-cdfLeft μ r)) ∂orderStatLaw m (n-1) := by
  classical
  let _ := hμ.1
  let ρ := (μ (Ici r)).toReal
  let ν := orderStatLaw m (n-1)
  let P := Measure.pi (fun _ : Fin n => μ)
  let f (x : ℝ) := (Ici r).indicator ENNReal.ofReal x
  let cnt (v : Fin n → ℝ) := (success (Ici r) v).card
  let bid (v : Fin n → ℝ) := (kthHighest (m+1) v).toReal
  have hf : Measurable f := ENNReal.measurable_ofReal.indicator measurableSet_Ici
  have hbid : Measurable bid := kth_meas (Nat.succ_pos m)
  have hbid' (v : Fin n → ℝ) : ENNReal.ofReal (bid v) = kthHighest (m+1) v := ENNReal.ofReal_toReal (kth_finite _ _)
  have decomp (v : Fin n → ℝ) :
      ((min m (cnt v):ℕ):ℝ≥0∞)*max (ENNReal.ofReal r) (kthHighest (m+1) v) =
        (m:ℝ≥0∞)*f (bid v) + ENNReal.ofReal r * (if cnt v ≤ m then (cnt v : ℝ≥0∞) else 0) := by
    rw [← hbid']
    by_cases h : m < cnt v
    · have hb : r ≤ bid v := by
        rcases hr.1.eq_or_lt with h0|hpos
        · exact h0 ▸ ENNReal.toReal_nonneg
        · exact (kth_ge_iff (Nat.succ_pos m) v hpos).mpr h
      simp [min_eq_left h.le,max_eq_right (ENNReal.ofReal_le_ofReal hb),f,h.not_ge,hb]
    · have small := le_of_not_gt h
      have no : r ≤ bid v → bid v ≤ 0 := by
        intro hh
        by_contra! H
        refine h (((kth_ge_iff (Nat.succ_pos m) v H).mp le_rfl).trans (Finset.card_le_card ?_))
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.trans (Finset.mem_filter.mp hj).2⟩
      have hb : bid v ≤ r := le_of_not_gt fun H => H.not_ge ((no H.le).trans hr.1)
      have hf0 : f (bid v) = 0 := by
        by_cases hh : r ≤ bid v
        · simp [f,hh,ENNReal.ofReal_eq_zero.mpr (no hh)]
        · simp [f,hh]
      simp [min_eq_right small,max_eq_left (ENNReal.ofReal_le_ofReal hb),small,hf0,mul_comm]
  have small := small_count hm hn μ (A := Ici r) measurableSet_Ici
  have H := transfer hm hn hμ f hf
  have calcRev : revOPTWith m n μ r =
      (n:ℝ≥0∞) * ((∫⁻ q, ENNReal.ofReal q * f (upperQuantile μ q) ∂ν) + revenueCurve μ ρ * ν (Ioi ρ)) := by
    unfold revOPTWith
    change (∫⁻ v, ((min m (cnt v):ℕ):ℝ≥0∞)*max (ENNReal.ofReal r) (kthHighest (m+1) v) ∂P) = _
    simp_rw [decomp]
    rw [lintegral_add_left (f := fun v => (m:ℝ≥0∞)*f (bid v)) (measurable_const.mul (hf.comp hbid)),lintegral_const_mul' _ _ (by simp),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change (m:ℝ≥0∞)*(∫⁻ v, f (kthHighest (m+1) v).toReal ∂Measure.pi (fun _ : Fin n => μ)) + _ = _
    rw [H]
    unfold cnt
    rw [small,show revenueCurve μ ρ = _ from reserve_curve hμ hr,ENNReal.ofReal_mul hr.1,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_add]
    congr 1
    dsimp only [ν,ρ]; ac_rfl
  rw [calcRev,← tail_eq r]
  congr 1
  change _ = ∫⁻ q, revenueCurve μ (min q ρ) ∂ν
  have ha : ∀ᵐ q ∂ν, q ∈ Ioc (0:ℝ) 1 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact stat_ae (by omega)
  have he : (∫⁻ q, ENNReal.ofReal q * f (upperQuantile μ q) ∂ν) =
      ∫⁻ q in Iic ρ, revenueCurve μ (min q ρ) ∂ν := by
    rw [← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr_ae
    filter_upwards [ha] with q hq
    have adj : r ≤ upperQuantile μ q ↔ q ≤ ρ := qadj hμ hq r
    by_cases hh : q ≤ ρ
    · rw [Set.indicator_of_mem (show q ∈ Iic ρ from hh),min_eq_left hh]
      simp [f,adj.mpr hh,revenueCurve,hq.1,hq.2,ENNReal.ofReal_mul hq.1.le]
    · simp [f,hh,mt adj.mp hh]
  rw [he,← setLIntegral_const,← lintegral_add_compl (μ := ν) (fun q => revenueCurve μ (min q ρ)) (measurableSet_Iic (a := ρ))]
  congr 1
  rw [compl_Iic]
  exact setLIntegral_congr_fun measurableSet_Ioi fun q hq => by rw [min_eq_right (le_of_lt hq)]

theorem solution (μ : Measure ℝ) (hμ : IsValueDist μ) (m n : ℕ) (hm : 1 ≤ m) :
    (m < n ∨ revenueCurve μ 1 = 0 → revVCG m n μ =
        (n : ℝ≥0∞) * ∫⁻ q, revenueCurve μ q ∂(orderStatLaw m (n - 1))) ∧
      (m ≤ n → ∀ r : ℝ, IsMonopolyReserve μ r →
        revOPTWith m n μ r = (n : ℝ≥0∞) *
          ∫⁻ q, revenueCurve μ (min q (1 - cdfLeft μ r)) ∂(orderStatLaw m (n - 1))) := by
  classical
  let _ := hμ.1
  constructor
  · intro h
    by_cases hn : m < n
    · exact vcg_id hμ hm hn
    have hR := h.resolve_left hn
    have hk (v : Fin n → ℝ) : kthHighest (m+1) v = 0 := by
      have hb (i : Fin n) : ¬ m+1 ≤ (Finset.univ.filter (fun j => v i ≤ v j)).card := by
        have H : (Finset.univ.filter (fun j => v i ≤ v j)).card ≤ n := by
          simpa using Finset.card_le_card (Finset.filter_subset (fun j => v i ≤ v j) Finset.univ)
        omega
      simp [kthHighest,hb]
    simp [revVCG,hk,orderStatLaw,show ¬ m ≤ n-1 by omega,hR]
  · intro hmn r hr
    rcases hmn.lt_or_eq with hn|rfl
    · exact opt_id hμ hm hn hr
    rw [balanced_reserve_revenue,orderStatLaw,if_neg (show ¬m ≤ m-1 by omega),lintegral_dirac,← tail_eq r,
      min_eq_right (show (μ (Ici r)).toReal ≤ 1 from ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))),
      reserve_curve hμ hr,ENNReal.ofReal_mul hr.1,ENNReal.ofReal_toReal (measure_ne_top _ _)]
