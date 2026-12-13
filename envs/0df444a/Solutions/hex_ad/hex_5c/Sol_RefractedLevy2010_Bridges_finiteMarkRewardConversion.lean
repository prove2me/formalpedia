-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteMarkRewardConversion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:55:13.606059+00:00
-- url     : https://prove2.me/submissions/12244df1-1144-4082-b94f-7d47572aa004

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped ENNReal Topology
noncomputable section

theorem solution (ν : Measure ℝ) [SFinite ν] (hν : IsLevyMeasure ν)
    (a : ℝ) (d f g : ℝ → ℝ) (hdm : Measurable d) (hd : ∀ᵐ y ∂volume, 0 ≤ d y)
    (hd0 : ∀ y ∉ Icc (0 : ℝ) a, d y = 0)
    (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ y, 0 ≤ f y ∧ 0 ≤ g y)
    (M : ℝ) (hM : ∀ y, f y ≤ M ∧ g y ≤ M) :
    let F (y : ℝ) := (∫ z in Iio (-y), f (y+z)*g y ∂ν) * d y
    let H (y : ℝ) := ENNReal.ofReal (d y) *
      (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂ν)
    (∀ᵐ y ∂volume, ENNReal.ofReal (F y) = H y) ∧
      Measurable F ∧ (∀ᵐ y ∂volume, 0 ≤ F y) ∧
      ((∫⁻ y, H y) < ⊤ → (∫⁻ y, H y) = ENNReal.ofReal (∫ y in Icc (0 : ℝ) a, F y)) := by
  classical
  let F (y : ℝ) := (∫ z in Iio (-y), f (y+z)*g y ∂ν) * d y
  let H (y : ℝ) := ENNReal.ofReal (d y) *
      (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂ν)
  have hM0 : 0 ≤ M := (hfg 0).1.trans (hM 0).1
  have he (y : ℝ) (hy : 0 < y) :
      (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂ν) =
      ENNReal.ofReal (∫ z in Iio (-y), f (y+z)*g y ∂ν) := by
    have hsmall : ν (Iio (-y)) < ⊤ :=
      (measure_mono (show Iio (-y) ⊆ {z : ℝ | y ≤ |z|} by
        intro z hz
        have h0 : z < 0 := (mem_Iio.mp hz).trans (neg_lt_zero.mpr hy)
        rw [mem_ofPred_eq,abs_of_neg h0]
        linarith [mem_Iio.mp hz])).trans_lt (hν.measure_setOf_abs_ge_lt_top hy)
    letI : IsFiniteMeasure (ν.restrict (Iio (-y))) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hsmall⟩
    have hI : IntegrableOn (fun z => f (y+z)*g y) (Iio (-y)) ν :=
      (integrable_const (M*M)).mono
        (((hf.comp (measurable_const.add measurable_id)).mul_const (g y)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfg (y+z)).1 (hfg y).2),
            abs_of_nonneg (mul_nonneg hM0 hM0)]
          exact mul_le_mul (hM (y+z)).1 (hM y).2 (hfg y).2 hM0)
    have hs : (fun z : ℝ => if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0) =
        (Iio (-y)).indicator (fun z => ENNReal.ofReal (f (y+z)*g y)) := by
      funext z
      by_cases hz : z < -y
      · rw [indicator_of_mem (show z ∈ Iio (-y) from hz),if_pos (by linarith)]
      · rw [indicator_of_notMem (show z ∉ Iio (-y) from hz),if_neg (by linarith)]
    rw [hs,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_eq_left.mpr (Iio_subset_Iio (neg_nonpos.mpr hy.le))]
    exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z =>
      mul_nonneg (hfg (y+z)).1 (hfg y).2)).symm
  have hEq : ∀ᵐ y ∂volume, ENNReal.ofReal (F y) = H y := by
    have hNZ : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hd,hNZ] with y hy hnz
    by_cases hyI : y ∈ Icc (0 : ℝ) a
    · have hyp : 0 < y := lt_of_le_of_ne hyI.1 (ne_comm.mp hnz)
      simp only [F,H,he y hyp]
      rw [mul_comm (∫ z in Iio (-y), f (y+z)*g y ∂ν),ENNReal.ofReal_mul hy]
    · simp [F,H,hd0 y hyI]
  have hFm : Measurable F := by
    let G (p : ℝ × ℝ) : ℝ := if p.2 < -p.1 then f (p.1+p.2)*g p.1 else 0
    have hG : Measurable G :=
      ((hf.comp (measurable_fst.add measurable_snd)).mul (hg.comp measurable_fst)).ite
        (measurableSet_lt measurable_snd measurable_fst.neg) measurable_const
    have hGi : Measurable (fun y => ∫ z, G (y,z) ∂ν) := hG.stronglyMeasurable.integral_prod_right'.measurable
    have hId (y : ℝ) : (∫ z, G (y,z) ∂ν) = ∫ z in Iio (-y), f (y+z)*g y ∂ν := by
      rw [← integral_indicator measurableSet_Iio]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => rfl
    have hi : Measurable (fun y => ∫ z in Iio (-y), f (y+z)*g y ∂ν) := by simpa only [hId] using hGi
    exact hi.mul hdm
  have hFp : ∀ᵐ y ∂volume, 0 ≤ F y := hd.mono fun y hy =>
    mul_nonneg (integral_nonneg fun z => mul_nonneg (hfg (y+z)).1 (hfg y).2) hy
  refine ⟨hEq,hFm,hFp,fun hfin => ?_⟩
  have hi : Integrable F volume := by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    change (∫⁻ y, ‖F y‖ₑ) < ⊤
    have hE : ∀ᵐ y ∂volume, ‖F y‖ₑ = H y := by
      filter_upwards [hFp,hEq] with y hy he
      simpa only [Real.enorm_of_nonneg hy] using he
    rwa [lintegral_congr_ae hE]
  rw [← lintegral_congr_ae hEq,← ofReal_integral_eq_lintegral_ofReal hi hFp,← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ Icc (0 : ℝ) a
    · rw [indicator_of_mem hy]
    · simp [F,indicator_of_notMem hy,hd0 y hy]
