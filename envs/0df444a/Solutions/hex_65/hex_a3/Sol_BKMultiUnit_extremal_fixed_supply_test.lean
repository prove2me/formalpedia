-- Prove2me | solution 1 for BKMultiUnit.extremal_fixed_supply_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:01:08.997367+00:00
-- url     : https://prove2.me/submissions/f2e9e76e-69b2-49ec-b4b6-93400f6661b5

import Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law
import Theorems.hex_f6.hex_2f.Thm_BKMultiUnit_capped_revenue_suffices
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model
import Theorems.hex_73.hex_0a.Thm_BKMultiUnit_pareto_reserve_minorant
import Definitions.hex_68.hex_b0.Def_BKMultiUnit_worstClass
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT

open BKMultiUnit MeasureTheory Set SinglePointPricing.Det
open scoped ENNReal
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

private lemma stat_ae {N m : ℕ} (hm : m < N) : ∀ᵐ q ∂orderStatLaw (m+1) N, q ∈ Ioc (0:ℝ) 1 := by
  rw [orderStatLaw,if_pos (show m+1 ≤ N from hm)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h : ∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1), q ≠ 0 := by apply ae_restrict_of_ae; simp [ae_iff]
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx hI
  exact ⟨lt_of_le_of_ne hI.1 hx.symm,hI.2⟩

private lemma tail_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (v : ℝ) :
    (μ (Ici v)).toReal = 1 - cdfLeft μ v := by
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne


private lemma seg {μ : Measure ℝ} (hμ : IsValueDist μ) (hc : IsAlphaSR 1 μ) {r : ℝ} (hr : 0 ≤ r)
    (hp : 0 < sf μ r) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Real.exp (t*Real.log (sf μ r)) ≤ sf μ (t*r) := by
  let _ := hμ.1
  have hz : sf μ 0 = 1 := by simp [sf,tail_eq,cdfLeft,hμ.2]
  have h0 : (0:ℝ) ∈ {v : ℝ | 0 ≤ v ∧ 0 < sf μ v} := ⟨le_rfl,hz ▸ zero_lt_one⟩
  have h1 : r ∈ {v : ℝ | 0 ≤ v ∧ 0 < sf μ v} := ⟨hr,hp⟩
  have H := hc.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have Hmem := hc.1 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,zero_add,GammaAInv,if_true,hz,Real.log_one,neg_zero] at H
  have Hpos : 0 < sf μ (t*r) := by simpa only [smul_eq_mul,mul_zero,zero_add] using Hmem.2
  exact (Real.le_log_iff_exp_le Hpos).mp (by linarith)

private lemma quantile_floor {μ : Measure ℝ} (hμ : IsValueDist μ) (hc : IsAlphaSR 1 μ) {r : ℝ}
    (hr : IsMonopolyReserve μ r) (hr0 : 0 < r) (hp : 0 < sf μ r) : Real.exp (-1) ≤ sf μ r := by
  let _ := hμ.1
  let u := -Real.log (sf μ r)
  by_contra! H
  have hu : 1 < u := by have := (Real.log_lt_iff_lt_exp hp).mpr H; dsimp [u]; linarith
  have ht : 1/u ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by linarith)).mpr hu.le⟩
  have hs := seg hμ hc hr.1 hp ht
  have hid : (1/u) * Real.log (sf μ r) = -1 := by change 1/(-Real.log (sf μ r))*Real.log (sf μ r) = -1; field_simp [show Real.log (sf μ r) ≠ 0 by dsimp [u] at hu; linarith]
  rw [hid] at hs
  have ht0 := mul_nonneg ht.1 hr.1
  have Hopt := hr.2 _ ht0
  simp only [← tail_eq] at Hopt
  change 1/u*r*sf μ (1/u*r) ≤ r*sf μ r at Hopt
  have H' : (1/u)*Real.exp (-1) ≤ sf μ r := by
    apply le_of_mul_le_mul_right _ hr0
    nlinarith only [Hopt,mul_le_mul_of_nonneg_left hs ht0]
  have hu0 : 0 < u := by linarith
  have H'' : Real.exp (-1) ≤ sf μ r*u := by rwa [show 1/u*Real.exp (-1) = Real.exp (-1)/u by ring,div_le_iff₀ hu0] at H'
  have hep : sf μ r * Real.exp u = 1 := by simp [u,Real.exp_neg,Real.exp_log hp, hp.ne']
  have HH := mul_le_mul_of_nonneg_right H'' (Real.exp_pos u).le
  rw [← Real.exp_add] at HH
  nlinarith only [HH,congrArg (· * u) hep,Real.add_one_lt_exp (show -1+u ≠ 0 by linarith)]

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

private lemma meas_card_eq {N k : ℕ} {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {v : Fin N → ℝ | (success A v).card = k} := by
  classical
  have he : {v : Fin N → ℝ | (success A v).card = k} =
        ⋃ s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin N))), success A ⁻¹' {s} := by
    ext v; simp
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber hA s)

private noncomputable def allocated (m n : ℕ) (F : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Fin n → ℝ, (min m (success (Ici r) v).card : ℕ) ∂Measure.pi (fun _ => F)

private lemma alloc_sum (m n : ℕ) (F : Measure ℝ) [IsProbabilityMeasure F] (r : ℝ) :
    allocated m n F r = ∑ k ∈ Finset.range (n+1), (min m k : ℕ) *
      ((n.choose k : ℝ≥0∞)*(F (Ici r))^k*(1-F (Ici r))^(n-k)) := by
  classical
  have he (v : Fin n → ℝ) : ((min m (success (Ici r) v).card : ℕ) : ℝ≥0∞) =
      ∑ k ∈ Finset.range (n+1), {w : Fin n → ℝ | (success (Ici r) w).card = k}.indicator (fun _ => ((min m k : ℕ):ℝ≥0∞)) v := by
    have hb : (success (Ici r) v).card ≤ n := by simpa using Finset.card_le_univ (success (Ici r) v)
    simp [indicator,Finset.sum_ite_eq,Nat.lt_succ_iff,hb]
  unfold allocated
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun k _ => measurable_const.indicator (meas_card_eq measurableSet_Ici))]
  simp_rw [lintegral_indicator (meas_card_eq measurableSet_Ici),setLIntegral_const,card_law F _ _ measurableSet_Ici,
    measure_compl measurableSet_Ici (measure_ne_top _ _),measure_univ]

private lemma model_exists {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {μ : Measure ℝ} (hμ : μ ∈ lambdaRegClass l)
    {r : ℝ} (hr : IsMonopolyReserve μ r) (hr0 : 0 < r) (hp : 0 < sf μ r) :
    let a := 1/sf μ r
    let T := if l = 0 then truncExp a else truncGP l a
    (l = 0 → a ≤ Real.exp 1) ∧ (0 < l → l < 1 → a ≤ (1-l)^(-1/l)) ∧
      IsValueDist T ∧ IsMonopolyReserve T a ∧
      T (Ici (1/sf μ r)) = μ (Ici r) ∧ ∀ q ∈ Ioc (0:ℝ) 1,
      (r*sf μ r)*upperQuantile T q ≤ min r (upperQuantile μ q) := by
  let _ := hμ.1.1
  let p := sf μ r
  let a := 1/p
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
  have ha : 1 ≤ a := (one_le_div hp).mpr hp1
  have ha0 : 0 < a := by linarith
  have hpa : p*a = 1 := by dsimp [a]; field_simp [show p ≠ 0 from hp.ne']
  have hF : ENNReal.ofReal p = μ (Ici r) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  let T := if l = 0 then truncExp a else truncGP l a
  suffices H : (l = 0 → a ≤ Real.exp 1) ∧ (0 < l → l < 1 → a ≤ (1-l)^(-1/l)) ∧
      IsValueDist T ∧ IsMonopolyReserve T a ∧ T (Ici a) = μ (Ici r) ∧
      (∀ v, a < v → T (Ici v) = 0) ∧ (∀ v ∈ Icc 0 a, sf T v ≤ sf μ (p*v*r)) by
    obtain ⟨hb1,hb2,hv,hm,hpT,hmax,hcmp⟩ := H
    refine ⟨hb1,hb2,hv,hm,hpT,fun q hq => ?_⟩
    let _ := hv.1
    let u := upperQuantile T q
    have hu : 0 ≤ u := le_csSup (cap T hq.1) (zeroMem hv hq.2)
    have hqt : q ≤ sf T u := (qadj hv hq _).mp le_rfl
    have hua : u ≤ a := by
      by_contra! hn
      simpa [sf,hmax u hn,not_le_of_gt hq.1] using hqt
    have ht : p*u ≤ 1 := (mul_le_mul_of_nonneg_left hua hp.le).trans_eq hpa
    refine le_min ?_ ((qadj hμ.1 hq _).mpr ?_)
    · change r*p*u ≤ r
      nlinarith only [mul_le_mul_of_nonneg_right ht hr0.le]
    · change q ≤ sf μ (r*p*u)
      rw [show r*p*u=p*u*r by ring]
      exact hqt.trans (hcmp u ⟨hu,hua⟩)
  by_cases hl0 : l = 0
  · subst l
    have hf := quantile_floor hμ.1 (by simpa using hμ.2.1) hr hr0 hp
    have hae : a ≤ Real.exp 1 := by
      rw [Real.exp_neg,← one_div] at hf
      exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using (div_le_iff₀ (Real.exp_pos 1)).mp hf)
    obtain ⟨hv,hm,ht⟩ := truncExp_model a ⟨ha,hae⟩
    simp only [T,if_true]
    refine ⟨fun _ => hae,by simp,hv.1,hm,?_,?_,?_⟩
    · rw [ht a ha0.le,if_pos le_rfl,neg_mul,div_mul_cancel₀ _ ha0.ne',Real.exp_neg,Real.exp_log ha0]
      simpa [a,one_div] using hF
    · intro v hh; rw [ht v (ha0.trans hh).le,if_neg hh.not_ge]
    · intro v hvv
      have hx : p*v ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hp.le hvv.1,(mul_le_mul_of_nonneg_left hvv.2 hp.le).trans_eq hpa⟩
      have H := seg hμ.1 (by simpa using hμ.2.1) hr.1 hp hx
      change (truncExp a (Ici v)).toReal ≤ _
      rw [ht _ hvv.1,if_pos hvv.2,ENNReal.toReal_ofReal (Real.exp_pos _).le]
      convert H using 2
      dsimp only [a]; rw [Real.log_div one_ne_zero hp.ne',Real.log_one]
      change -( (0-Real.log p)/(1/p))*v = p*v*Real.log p
      simp only [div_eq_mul_inv,one_mul,inv_inv]; ring
  · have hlp : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl0)
    obtain ⟨hb,hfloor⟩ := pareto_reserve_minorant l ⟨hlp,hl.2⟩ μ hμ r hr hr0 hp
    have hu (hl1 : l < 1) : a ≤ (1-l)^(-1/l) := by
      apply (Real.rpow_le_rpow_iff (by positivity : 0 ≤ a) (Real.rpow_nonneg (sub_nonneg.mpr hl.2) _) hlp).mp
      rw [← Real.rpow_mul (sub_nonneg.mpr hl.2),show -1/l*l = -1 by field_simp,Real.rpow_neg_one,← one_div]
      exact (le_div_iff₀ (sub_pos.mpr hl1)).mpr (by simpa [mul_comm,a,p] using hb)
    obtain ⟨hv,hm,ht⟩ := truncGP_model l a ⟨hlp,hl.2⟩ ha hu
    simp only [T,if_neg hl0]
    refine ⟨fun h => (hl0 h).elim,fun _ => hu,hv.1,hm,?_,?_,?_⟩
    · rw [ht a ha0.le,if_pos le_rfl,div_mul_cancel₀ _ ha0.ne',sub_add_cancel,← Real.rpow_mul ha0.le,show l*(-1/l)=-1 by field_simp,Real.rpow_neg_one]
      simpa [a,one_div] using hF
    · intro v hh; rw [ht v (ha0.trans hh).le,if_neg hh.not_ge]
    · intro v hvv
      have hx : p*v ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hp.le hvv.1,(mul_le_mul_of_nonneg_left hvv.2 hp.le).trans_eq hpa⟩
      have H := hfloor _ hx
      change (truncGP l a (Ici v)).toReal ≤ _
      have hpos : 0 ≤ (a^l-1)/a*v+1 := by
        have := mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow ha hlp.le)) ha0.le) hvv.1
        linarith
      rw [ht v hvv.1,if_pos hvv.2,ENNReal.toReal_ofReal (Real.rpow_nonneg hpos _)]
      convert H using 2
      change (a^l-1)/a*v+1 = 1+(a^l-1)*(p*v)
      have hi : a⁻¹ = p := by simp [a,one_div]
      rw [div_eq_mul_inv,hi]; ring

private lemma cap_compare {s N : ℕ} (hN : s < N) {F T : Measure ℝ} (hF : IsValueDist F) (hT : IsValueDist T)
    {r c : ℝ} (hc : 0 ≤ c) (h : ∀ q ∈ Ioc (0:ℝ) 1, c*upperQuantile T q ≤ min r (upperQuantile F q)) :
    ENNReal.ofReal c * revVCG s N T ≤ (s:ℝ≥0∞) *
      ∫⁻ v : Fin N → ℝ, min (ENNReal.ofReal r) (kthHighest (s+1) v) ∂Measure.pi (fun _ => F) := by
  rw [revVCG,lintegral_const_mul' _ _ (by simp),mul_left_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_of_nonneg_left _ zero_le
  have ht := order_statistic_quantile_law (by omega : 1 ≤ s+1) hN T hT
    (fun z => ENNReal.ofReal c * ENNReal.ofReal z) (measurable_const.mul ENNReal.measurable_ofReal)
  have hf := order_statistic_quantile_law (by omega : 1 ≤ s+1) hN F hF
    (fun z => min (ENNReal.ofReal r) (ENNReal.ofReal z)) (measurable_const.min ENNReal.measurable_ofReal)
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at ht hf
  rw [ht,hf]
  apply lintegral_mono_ae
  filter_upwards [stat_ae hN] with q hq
  rw [← ENNReal.ofReal_mul hc]
  exact le_min (ENNReal.ofReal_le_ofReal ((h q hq).trans (min_le_left ..)))
    (ENNReal.ofReal_le_ofReal ((h q hq).trans (min_le_right ..)))

private lemma required_supply {s m n k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hsm : s ≤ m) {Γ : ℝ} (hΓ : 0 < Γ)
    (h : ENNReal.ofReal Γ * revOPTWith m n (Measure.dirac 1) 1 ≤ revVCG s (n+k) (Measure.dirac 1)) :
    Γ*(m:ℝ) ≤ s ∧ s < n+k := by
  classical
  have ae_one (N : ℕ) : ∀ᵐ v ∂Measure.pi (fun _ : Fin N => Measure.dirac (1:ℝ)), ∀ i, v i = 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin N => Measure.dirac (1:ℝ)) i).quasiMeasurePreserving.ae
      (by simp [ae_dirac_eq] : ∀ᵐ x ∂Measure.dirac (1:ℝ), x = 1)
  have opt : (m:ℝ≥0∞) ≤ revOPTWith m n (Measure.dirac 1) 1 := by
    rw [revOPTWith,← show (∫⁻ _v : Fin n → ℝ, (m:ℝ≥0∞) ∂Measure.pi (fun _ => Measure.dirac (1:ℝ)))=m by simp]
    apply lintegral_mono_ae
    filter_upwards [ae_one n] with v hv
    simpa [hv,Nat.min_eq_left hmn] using (mul_le_mul_of_nonneg_left (le_max_left (1:ℝ≥0∞) (kthHighest (m+1) v)) (zero_le : 0 ≤ (m:ℝ≥0∞)))
  have ub : revVCG s (n+k) (Measure.dirac 1) ≤ (s:ℝ≥0∞) * (if s < n+k then 1 else 0) := by
    rw [revVCG,← show (∫⁻ _v : Fin (n+k) → ℝ, (s:ℝ≥0∞) * (if s < n+k then 1 else 0) ∂Measure.pi (fun _ => Measure.dirac (1:ℝ))) = (s:ℝ≥0∞) * (if s < n+k then 1 else 0) by simp]
    apply lintegral_mono_ae
    filter_upwards [ae_one (n+k)] with v hv
    apply mul_le_mul_of_nonneg_left _ zero_le
    by_cases hs : s < n+k
    · rw [if_pos hs,kthHighest]
      exact Finset.sup_le fun i _ => by simp [hv]
    · simp [kthHighest,hv,hs,show ¬ s+1 ≤ n+k by omega]
  have H := ((mul_le_mul_of_nonneg_left opt zero_le).trans h).trans ub
  by_cases hs : s < n+k
  · refine ⟨?_,hs⟩
    rw [if_pos hs,mul_one] at H
    have H' := ENNReal.toReal_mono (by simp : (s:ℝ≥0∞) ≠ ⊤) H
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hΓ.le] using H'
  · simp [hs,ENNReal.ofReal_pos.mpr hΓ |>.ne',hm.ne'] at H

private lemma allocated_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ} (hp : μ (Ici r) = 0) (m n : ℕ) :
    allocated m n μ r = 0 := by
  rw [alloc_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0 <;> simp [hp,hi,zero_pow]

private lemma reserve_base (T : Measure ℝ) (m n : ℕ) (a : ℝ) :
    ENNReal.ofReal a * allocated m n T a ≤ revOPTWith m n T a := by
  rw [allocated,revOPTWith,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro v
  dsimp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) zero_le

theorem solution (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (s m n k : ℕ) (hs : s ≤ m) (hm : m ≤ n)
    (Γ : ℝ) (hΓ : Γ ∈ Ioc (0:ℝ) 1) :
    (∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) ↔
    (∀ a : ℝ, 1 ≤ a → (l = 0 → a ≤ Real.exp 1) → (0 < l → l < 1 → a ≤ (1-l)^(-1/l)) →
      let T := if l = 0 then truncExp a else truncGP l a
      ENNReal.ofReal Γ * revOPTWith m n T a ≤ revVCG s (n+k) T) := by
  constructor
  · intro H a ha he hg
    let T := if l=0 then truncExp a else truncGP l a
    have ht : T ∈ lambdaRegClass l ∧ IsMonopolyReserve T a := by
      by_cases hl0 : l=0
      · subst l
        have h := truncExp_model a ⟨ha,he rfl⟩
        simpa [T] using And.intro h.1 h.2.1
      · have hlp : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl0)
        have h := truncGP_model l a ⟨hlp,hl.2⟩ ha (hg hlp)
        simpa [T,hl0] using And.intro h.1 h.2.1
    exact (mul_le_mul_of_nonneg_left (le_iSup₂_of_le a ht.2 le_rfl : revOPTWith m n T a ≤ revOPT m n T) zero_le).trans (H T ht.1)
  · intro H μ hμ
    by_cases hm0 : m=0
    · simp [hm0,revOPT,revOPTWith]
    have hone : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hbound (hp : 0 < l) (hl1 : l < 1) : 1 ≤ (1-l)^(-1/l) := by
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hl1) (by linarith) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
    have hconst := H 1 le_rfl (fun _ => hone) hbound
    have hdir : (if l=0 then truncExp 1 else truncGP l 1) = Measure.dirac 1 := by
      split <;> simp [truncGP,truncExp]
    rw [hdir] at hconst
    obtain ⟨hS,hN⟩ := required_supply (Nat.pos_of_ne_zero hm0) hm hs hΓ.1 hconst
    let _ := hμ.1.1
    rw [revOPT,ENNReal.mul_iSup]
    apply iSup_le; intro r
    rw [ENNReal.mul_iSup]
    apply iSup_le; intro hr
    apply capped_revenue_suffices s m n k hs Γ r ⟨hΓ.1.le,hΓ.2⟩ hS μ
    change ENNReal.ofReal Γ * (ENNReal.ofReal r * allocated m n μ r) ≤ _
    by_cases hr0 : 0 < r
    · by_cases hp : 0 < sf μ r
      · let p := sf μ r
        let a := 1/p
        let c := r*p
        let T := if l=0 then truncExp a else truncGP l a
        have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
        have ha : 1 ≤ a := (one_le_div hp).mpr hp1
        have hc : 0 ≤ c := mul_nonneg hr0.le hp.le
        obtain ⟨hb1,hb2,hT,_,hprob,hquant⟩ := model_exists hl hμ hr hr0 hp
        let _ := hT.1
        have heq : allocated m n T a = allocated m n μ r := by
          rw [alloc_sum,alloc_sum]; simp only [show T (Ici a) = μ (Ici r) from hprob]
        have hscale : c*a = r := by dsimp [c,a]; field_simp [show p ≠ 0 from hp.ne']
        have hcomp := cap_compare hN hμ.1 hT hc hquant
        calc
          _ = ENNReal.ofReal c * (ENNReal.ofReal Γ * (ENNReal.ofReal a * allocated m n T a)) := by
            rw [heq,← hscale,ENNReal.ofReal_mul hc]; ac_rfl
          _ ≤ ENNReal.ofReal c * (ENNReal.ofReal Γ * revOPTWith m n T a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (reserve_base ..) zero_le) zero_le
          _ ≤ ENNReal.ofReal c * revVCG s (n+k) T := mul_le_mul_of_nonneg_left (H a ha hb1 hb2) zero_le
          _ ≤ _ := hcomp
      · have hh : (μ (Ici r)).toReal = 0 := le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg
        have hz := (ENNReal.toReal_eq_zero_iff _).mp hh |>.resolve_right (measure_ne_top _ _)
        simp [allocated_zero hz]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hr0)]
