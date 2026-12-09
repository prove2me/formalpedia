-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.affineProfileGeneratorIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:09.97002+00:00
-- url     : https://prove2.me/submissions/4179c3aa-b7b5-4dc4-bdf1-a99e24f3453a

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b x : ℝ) (hx : b < x) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    Continuous Z → Monotone Z → (∀ t, 0 ≤ Z t) → 0 < g b →
    L.GeneratorIntegrable (barrierProfile L p q W b) x := by
  dsimp only
  intro hZ hmono hnonneg hgb
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let a : ℝ → ℝ := fun y => y-b+Z b/g b
  have he : f =ᶠ[𝓝 x] a := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (not_le.mpr hy)
  have hd : deriv f x = 1 :=
    ((((hasDerivAt_id x).sub_const b).add_const (Z b/g b)).congr_of_eventuallyEq he).deriv
  have hfx : f x = a x := if_neg (not_le.mpr hx)
  have hn (t : ℝ) : 0 ≤ f t := by
    change 0 ≤ if t ≤ b then Z t/g b else a t
    split_ifs with h
    · exact div_nonneg (hnonneg _) hgb.le
    · exact add_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (div_nonneg (hnonneg _) hgb.le)
  have hm (t : ℝ) (ht : t ≤ x) : f t ≤ f x := by
    rw [hfx]
    change (if t ≤ b then Z t/g b else a t) ≤ a x
    split_ifs with h
    · exact (div_le_div_of_nonneg_right (hmono h) hgb.le).trans (by dsimp [a]; linarith)
    · dsimp [a]
      linarith
  let δ : ℝ := min 1 (x-b) / 2
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one (sub_pos.mpr hx)) (by norm_num)
  have hδ₁ : δ ≤ 1/2 := by dsimp [δ]; linarith [min_le_left (1 : ℝ) (x-b)]
  have hδ₂ : δ ≤ (x-b)/2 := by dsimp [δ]; linarith [min_le_right (1 : ℝ) (x-b)]
  let K : ℝ := (f x+1)/δ^2
  have hK : 0 ≤ K := div_nonneg (by linarith [hn x]) (sq_nonneg _)
  let J := SpectrallyNegativeLevy.generatorIntegrand f x
  have hMf : Measurable f := by
    unfold f barrierProfile
    exact Measurable.ite measurableSet_Iic (hZ.measurable.div_const _) (by fun_prop)
  have hMJ : Measurable J := by
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    rw [hd]
    exact ((hMf.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))
  change Integrable J (L.ν.restrict (Iio (0 : ℝ)))
  refine ((levyWeight_integrable L).integrableOn (s := Iio (0 : ℝ))).const_mul K |>.mono'
    hMJ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
  have hy' := mem_Iio.mp hy
  have hbase : 0 ≤ min 1 (y^2) := le_min (by norm_num) (sq_nonneg _)
  by_cases h : -δ ≤ y
  · have hxb : b < x+y := by linarith
    have hfy : f (x+y) = a (x+y) := if_neg (not_le.mpr hxb)
    have hI : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hJ0 : J y = 0 := by
      simp only [J, SpectrallyNegativeLevy.generatorIntegrand, hd,hfx,hfy,indicator_of_mem hI,
        Pi.one_apply,a,one_mul,mul_one]
      ring
    rw [hJ0,norm_zero]
    exact mul_nonneg hK hbase
  · have hdiff : |f (x+y)-f x| ≤ f x := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hm (x+y) (by linarith)))]
      linarith [hn (x+y)]
    have hyI : |y*(Ioo (-1 : ℝ) 1).indicator 1 y| ≤ 1 := by
      by_cases hy'' : y ∈ Ioo (-1 : ℝ) 1
      · simp only [indicator_of_mem hy'',Pi.one_apply,mul_one]
        exact (abs_le.mpr ⟨hy''.1.le,hy''.2.le⟩)
      · simp [indicator_of_notMem hy'']
    have hJ : ‖J y‖ ≤ f x+1 := by
      simp only [J,SpectrallyNegativeLevy.generatorIntegrand,hd,one_mul,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add hdiff hyI)
    have hδsq : δ^2 ≤ min 1 (y^2) := le_min (by nlinarith) (by
      have hyδ : δ ≤ -y := by linarith
      nlinarith [mul_self_le_mul_self hδ.le hyδ])
    have hKδ : K * δ^2 = f x+1 :=
      div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')
    exact hJ.trans (hKδ ▸ mul_le_mul_of_nonneg_left hδsq hK)
