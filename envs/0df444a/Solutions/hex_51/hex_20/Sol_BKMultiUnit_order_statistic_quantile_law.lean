-- Prove2me | solution 1 for BKMultiUnit.order_statistic_quantile_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:20:14.297877+00:00
-- url     : https://prove2.me/submissions/030646f6-0476-4be9-b3aa-8fcde17b0e41

import Theorems.hex_55.hex_5e.Thm_binomial_upper_tail_eq_incomplete_beta
import Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw
import Definitions.hex_10.hex_4a.Def_BKMultiUnit_revenueCurve
import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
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

private lemma rank_law (μ : Measure ℝ) (hμ : IsValueDist μ) {N m : ℕ} (hm : m < N) :
    (Measure.pi (fun _ : Fin N => μ)).map (fun v => (kthHighest (m+1) v).toReal) =
    (orderStatLaw (m+1) N).map (valueAt μ) := by
  let _ := hμ.1
  let _ := stat_prob hm
  apply Measure.ext_of_Ici
  intro x
  rw [Measure.map_apply (kth_meas (by omega)) measurableSet_Ici,Measure.map_apply (valueAt_meas hμ) measurableSet_Ici]
  by_cases hx : 0 < x
  · have he : (fun v : Fin N → ℝ => (kthHighest (m+1) v).toReal) ⁻¹' Ici x = {v | m < (success (Ici x) v).card} := by
      ext v; exact kth_ge_iff (by omega) v hx
    rw [he,converted_count μ N m measurableSet_Ici]
    let z := (μ (Ici x)).toReal
    have hz : z ∈ Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg, by simpa [z] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) (prob_le_one (μ := μ) (s := Ici x))⟩
    rw [← stat_cdf hm hz]
    apply measure_congr
    filter_upwards [stat_ae hm] with q hq
    exact propext (by change q ≤ z ↔ x ≤ valueAt μ q; rw [valueAt,if_pos hq,qadj hμ hq])
  · have hn := le_of_not_gt hx
    simp [eq_univ_iff_forall.mpr (show ∀ v : Fin N → ℝ, v ∈ (fun v => (kthHighest (m+1) v).toReal) ⁻¹' Ici x from fun _ => hn.trans ENNReal.toReal_nonneg),
      eq_univ_iff_forall.mpr (show ∀ q, q ∈ (valueAt μ) ⁻¹' Ici x from fun q => hn.trans (valueAt_nonneg hμ q))]

theorem solution {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (μ : Measure ℝ) (hμ : IsValueDist μ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : Fin N → ℝ, f (kthHighest k v).toReal ∂Measure.pi (fun _ : Fin N => μ)) =
    ∫⁻ q, f (upperQuantile μ q) ∂orderStatLaw k N := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [← lintegral_map hf (kth_meas hk),rank_law μ hμ hkN,lintegral_map hf (valueAt_meas hμ)]
  apply lintegral_congr_ae
  filter_upwards [stat_ae hkN] with q hq
  simp [valueAt,hq]
