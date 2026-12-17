-- Prove2me | solution 1 for AnonPricingLarge.proposition_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:24.127429+00:00
-- url     : https://prove2.me/submissions/a7994f91-e63d-476c-86ab-140debef01cd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0b.hex_03.Thm_AnonPricingLarge_finite_order_statistic_bounds
import Theorems.hex_59.hex_95.Thm_AnonPricingLarge_corollary_1
import Theorems.hex_97.hex_16.Thm_AnonPricingLarge_corollary_2

open MeasureTheory Filter Topology AnonPricingLarge Set
open scoped ENNReal

theorem solution :
    (∀ (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (δ p : ℝ),
      1 ≤ j → 0 ≤ δ → δ ≤ 1 / (4 * (j : ℝ)) → 0 < p →
      (∀ i, 1 - δ ≤ ((F i : Measure ℝ) (Set.Iic p)).toReal) →
      (1 - δ * j) * approxOrderStat F j p ≤ orderStatCDF F j p ∧
        orderStatCDF F j p ≤ (1 + 2 * δ * j) * approxOrderStat F j p) ∧
    (∀ (k j : ℕ) (p : ℝ) (N : ℕ → ℕ) (F : (m : ℕ) → Fin (N m) → ProbabilityMeasure ℝ) (ε : ℕ → ℝ),
      1 ≤ k → 1 ≤ j → j ≤ k → 1 / (k : ℝ) ≤ p →
      (∀ m, 0 < ε m ∧ ε m ≤ 1) → Tendsto ε atTop (𝓝 0) →
      (∀ m i, IsValueLaw (F m i : Measure ℝ)) →
      (∀ m i, QuerySampleRev.Supplement.IsQuasiRegular (F m i : Measure ℝ)) →
      (∀ m, AP k (F m) = 1) → (∀ m, OPT k (F m) < ⊤) →
      (∀ m, IsEpsLarge k (ε m) (F m)) →
      Tendsto (fun m => orderStatCDF (F m) j p - approxOrderStat (F m) j p) atTop (𝓝 0)) := by
  refine ⟨fun n F j δ p hj hδ hs _ hF => finite_order_statistic_bounds n F j δ p hj hδ hs hF, ?_⟩
  intro k j p N F ε hk hj hjk hp hε hlim hval hqr hAP hfin hlarge
  by_cases hsingle : j = 1
  · subst j
    have h (m : ℕ) : approxOrderStat (F m) 1 p = orderStatCDF (F m) 1 p := by
      by_cases hz : orderStatCDF (F m) 1 p = 0 <;> simp [approxOrderStat,hz]
    simpa [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hk2 : 2 ≤ k := by omega
  obtain ⟨_,C,_,hC,H⟩ := corollary_1
  let L := C * Real.log k
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hL : 0 < L := mul_pos hC (Real.log_pos hk')
  let δ (m : ℕ) := ε m * k * L
  have hδ (m : ℕ) : 0 ≤ δ m := by dsimp [δ]; positivity [(hε m).1]
  have hδlim : Tendsto δ atTop (𝓝 0) := by simpa [δ] using (hlim.mul_const (k:ℝ)).mul_const L
  have hsmall := hδlim.eventually_lt_const (by positivity : (0:ℝ) < 1/(4*(j:ℝ)))
  have tail (m : ℕ) (i : Fin (N m)) : 1 - δ m ≤ ((F m i : Measure ℝ) (Iic p)).toReal := by
    have hbound : OPT k (F m) / AP k (F m) ≤ gapQR k := by
      apply le_iSup_of_le (N m); apply le_iSup_of_le (F m)
      exact le_iSup_of_le ⟨hval m,hqr m,by simp [hAP],hfin m⟩ le_rfl
    have hopt : OPT k (F m) ≤ ENNReal.ofReal L := by simpa [hAP,L] using hbound.trans (H k hk2).2
    exact corollary_2 k hk _ L (hε m).1 (hε m).2 _ _ (hval m) (hqr m) (hlarge m) (hAP m) hopt p hp i
  apply squeeze_zero_norm' _ (by simpa using (hδlim.mul_const (4*(j:ℝ))))
  filter_upwards [hsmall] with m hm
  obtain ⟨hl,hu⟩ := finite_order_statistic_bounds _ _ _ _ _ hj (hδ m) hm.le (tail m)
  have hunit : orderStatCDF (F m) j p ≤ 1 := by
    unfold orderStatCDF
    change (Measure.pi _).real _ ≤ 1
    apply le_trans (measureReal_mono (subset_univ _))
    simp
  have hprod : δ m * (j:ℝ) ≤ 1/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(j:ℝ))).mp hm.le
    linarith
  have hn : 0 ≤ approxOrderStat (F m) j p := by
    unfold approxOrderStat
    split_ifs with hz
    · rfl
    have hD : 0 < orderStatCDF (F m) 1 p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    have hD1 : orderStatCDF (F m) 1 p ≤ 1 := by
      change (Measure.pi _).real _ ≤ 1
      apply le_trans (measureReal_mono (subset_univ _)); simp
    have : 0 ≤ -Real.log (orderStatCDF (F m) 1 p) := neg_nonneg.mpr (Real.log_nonpos hD.le hD1)
    positivity
  have htwo : approxOrderStat (F m) j p ≤ 2 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hprod)]
  rw [Real.norm_eq_abs,abs_le]
  have hdj : 0 ≤ δ m * (j:ℝ) := mul_nonneg (hδ m) (by positivity)
  constructor <;> nlinarith [mul_nonneg hdj (sub_nonneg.mpr htwo)]
