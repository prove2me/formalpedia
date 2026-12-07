-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_driver_strict_negative_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:51:31.030512+00:00
-- url     : https://prove2.me/submissions/2fe515f4-32e5-456a-8383-6a22bbac3d17

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (X : Time → Ω → ℝ) (hX : ∀ t w, L.X t w = -X t w)
    (hHit : Measurable (Levy.firstStrictNegative X))
    (hNo : ¬ (∀ᵐ w ∂P, Monotone (fun t => X t w))) :
    ∀ᵐ w ∂P, Levy.firstStrictNegative X w = 0 := by
  let τ := Levy.firstStrictNegative X
  have he (w : Ω) : Kyprianou.Ch03.firstHittingTime L.X (Ioi (0 : ℝ)) w = τ w := by
    unfold Kyprianou.Ch03.firstHittingTime τ Levy.firstStrictNegative
    apply congrArg sInf
    ext u
    constructor
    · rintro ⟨t,⟨_,hPos⟩,rfl⟩
      exact ⟨ENNReal.coe_ne_top,by simpa [hX,Set.mem_Ioi] using hPos⟩
    · intro hu
      refine ⟨ENNReal.toNNReal (u : Mass),⟨?_,?_⟩,ENNReal.coe_toNNReal hu.1⟩
      · by_contra! h
        have hU : ENNReal.toNNReal (u : Mass) = 0 := nonpos_iff_eq_zero.mp h
        have H := hu.2
        rw [hU] at H
        have h0 : X 0 w = 0 := by
          have hh := hX 0 w
          rw [L.X_zero] at hh
          exact neg_eq_zero.mp hh.symm
        exact (lt_irrefl (0:ℝ)) (h0 ▸ H)
      · simpa [hX,Set.mem_Ioi] using hu.2
  have hND : ¬ (∀ᵐ w ∂P, Antitone (fun t => L.X t w)) := by
    intro h
    apply hNo
    filter_upwards [h] with w hw
    intro s t hst
    exact neg_le_neg_iff.mp (by simpa only [hX] using hw hst)
  obtain ⟨φ,_,_,_,hLap⟩ := Kyprianou.Ch03.upwardFirstPassageLaplaceTransform P F L hND
    1 zero_le_one
  let f (w : Ω) : ℝ := if τ w = ⊤ then 0 else Real.exp (-(τ w).toReal)
  have hF : Measurable f := measurable_const.piecewise (hHit (measurableSet_singleton ⊤))
    hHit.ennreal_toReal.neg.exp
  have hB (w : Ω) : f w ∈ Icc (0:ℝ) 1 := by
    by_cases hw : τ w = ⊤
    · simp [f,hw]
    · refine ⟨?_,?_⟩
      · simp [f,hw,Real.exp_nonneg]
      · simpa only [f,if_neg hw,Real.exp_le_one_iff] using neg_nonpos.mpr ENNReal.toReal_nonneg
  have hi : Integrable f P := (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hB w).1]; exact (hB w).2)
  have hInt : (∫ w,f w ∂P) = 1 := by
    have H := hLap 0 le_rfl (fun w => (τ w).toNNReal)
      (fun w h => by
        rw [he] at h ⊢
        have h' : τ w ≠ ⊤ := fun hh => by rw [hh] at h; change false = true at h; contradiction
        exact (ENNReal.coe_toNNReal h').symm)
    simp only [one_mul,mul_zero,Real.exp_zero] at H
    rw [← H]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    dsimp only
    rw [he]
    change f w = if τ w = ⊤ then 0 else Real.exp (-1 * ((τ w).toNNReal : ℝ))
    by_cases hw : τ w = ⊤
    · rw [if_pos hw,show f w = 0 from if_pos hw]
    · rw [if_neg hw,show f w = _ from if_neg hw, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal hw]
      simp
  have hDiff : (∫ w, (1:ℝ)-f w ∂P) = 0 := by
    rw [integral_sub (integrable_const _) hi,hInt]
    simp
  have hAE := (integral_eq_zero_iff_of_nonneg (fun w => sub_nonneg.mpr (hB w).2)
    ((integrable_const (1:ℝ)).sub hi)).mp hDiff
  filter_upwards [hAE] with w hw
  change 1 - f w = 0 at hw
  have hb : f w = 1 := by linarith
  by_cases h : τ w = ⊤
  · simp [f,h] at hb
  · simp only [f,if_neg h] at hb
    have hZ : -(τ w).toReal = 0 := Real.exp_eq_exp.mp (hb.trans Real.exp_zero.symm)
    exact ((ENNReal.toReal_eq_zero_iff (τ w)).mp (neg_eq_zero.mp hZ)).resolve_right h
