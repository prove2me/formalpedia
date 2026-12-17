-- Prove2me | solution 1 for AnonPricingLarge.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:12:59.871144+00:00
-- url     : https://prove2.me/submissions/c0f89596-5f9f-4d54-9ba7-c1231d9a0584

import Mathlib
import Definitions.hex_c2.hex_de.Def_QuerySampleRev_Supplement_IsQuasiRegular
import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_3a.hex_bb.Def_AnonPricingLarge_IsEpsLarge

open MeasureTheory Filter Topology
open scoped ENNReal
open AnonPricingLarge QuerySampleRev

theorem solution (k : ℕ) (hk : 1 ≤ k) (ε L : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ)
    (hval : ∀ i, IsValueLaw (F i : Measure ℝ))
    (hqr : ∀ i, QuerySampleRev.Supplement.IsQuasiRegular (F i : Measure ℝ))
    (hlarge : IsEpsLarge k ε F) (hAP : AP k F = 1) (hOPT : OPT k F ≤ ENNReal.ofReal L)
    (p : ℝ) (hp : 1 / (k : ℝ) ≤ p) (i : Fin n) :
    1 - ε * k * L ≤ ((F i : Measure ℝ) (Set.Iic p)).toReal := by
  have mono (q : ℝ) (hq : 0 ≤ q) (j : Fin n) :
      ENNReal.ofReal q * (F j : Measure ℝ) (Set.Ici q) ≤ ENNReal.ofReal ε * ENNReal.ofReal L :=
    calc
      _ ≤ rStar (F j : Measure ℝ) := le_iSup_of_le q (le_iSup_of_le hq le_rfl)
      _ ≤ _ := (hlarge j).trans (by gcongr)
  have hL : 0 ≤ L := by
    by_contra! h
    have hzero : AP k F ≤ 0 := by
      apply iSup_le
      intro q
      apply iSup_le
      intro hq
      rcases hq.eq_or_lt with hq | hq
      · subst q; simp [apRevenue]
      have hnull (j : Fin n) : (F j : Measure ℝ) (Set.Ici q) = 0 := by
        have hh := mono q hq.le j
        simpa [ENNReal.ofReal_eq_zero.mpr h.le, ne_of_gt (ENNReal.ofReal_pos.mpr hq)] using hh
      have hae : ∀ᵐ v ∂profileLaw F, ∀ j, ¬ q ≤ v j := by
        apply ae_all_iff.2
        intro j
        rw [ae_iff]
        simp only [not_not]
        change (Measure.pi (fun i => (F i : Measure ℝ))) ((Function.eval j) ⁻¹' Set.Ici q) = 0
        rw [(measurePreserving_eval (fun i => (F i : Measure ℝ)) j).measure_preimage measurableSet_Ici.nullMeasurableSet]
        exact hnull j
      apply le_of_eq
      unfold apRevenue
      rw [lintegral_congr_ae (g := fun _ => 0) (by filter_upwards [hae] with v hv; simp [hv])]
      simp
    simp [hAP] at hzero
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have H := ENNReal.toReal_mono (by finiteness) (mono p hp'.le i)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp'.le, ENNReal.toReal_ofReal hε0.le,
    ENNReal.toReal_ofReal hL] at H
  have hkp : 1 ≤ p * k := (div_le_iff₀ hk').mp hp
  have htail := mul_le_mul_of_nonneg_right hkp (ENNReal.toReal_nonneg (a := (F i : Measure ℝ) (Set.Ici p)))
  have hscale := mul_le_mul_of_nonneg_right H hk'.le
  have hm := measureReal_mono (μ := (F i : Measure ℝ)) (Set.Ioi_subset_Ici_self : Set.Ioi p ⊆ Set.Ici p)
  have hc := measureReal_add_measureReal_compl (μ := (F i : Measure ℝ)) (measurableSet_Iic (a := p))
  simp only [Set.compl_Iic, Measure.real, measure_univ, ENNReal.toReal_one] at hm hc
  nlinarith
