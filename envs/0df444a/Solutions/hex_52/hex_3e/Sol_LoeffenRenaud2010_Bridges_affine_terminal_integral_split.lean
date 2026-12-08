-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.affine_terminal_integral_split
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:16:57.675586+00:00
-- url     : https://prove2.me/submissions/fd9f270c-9656-46b4-9809-e4d3e784a2f2

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hτ : Measurable (ruinTime X x D))
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P) :
    Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P ∧
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x S K D w ∂P) =
      S * (∫ w, LoeffenRenaud2010.discountedTerminal X q x 1 0 D w ∂P) +
      K * (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 D w ∂P) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let Z := LoeffenRenaud2010.discountedTerminal X q x 0 1 D
  let G := LoeffenRenaud2010.discountedTerminal X q x 1 0 D
  let H := LoeffenRenaud2010.discountedTerminal X q x S K D
  have hG : G = fun w => if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal) := by
    funext w
    simp [G,LoeffenRenaud2010.discountedTerminal]
  have hGm : Measurable G := by
    rw [hG]
    exact Measurable.ite (hτ (measurableSet_singleton _)) measurable_const
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hτ).const_mul (-q)))
  have hGi : Integrable G P := by
    refine (integrable_const (1 : ℝ)).mono' hGm.aestronglyMeasurable (ae_of_all _ ?_)
    intro w
    rw [hG]
    dsimp only
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg
  have hH : H = fun w => S*G w + K*Z w := by
    funext w
    by_cases hw : ruinTime X x D w = ⊤
    · simp [H,G,Z,LoeffenRenaud2010.discountedTerminal,hw]
    · simp [H,G,Z,LoeffenRenaud2010.discountedTerminal,hw]
      ring
  change Integrable H P ∧ (∫ w, H w ∂P) = _
  rw [hH]
  constructor
  · exact (hGi.const_mul S).add (hI.const_mul K)
  · rw [integral_add (hGi.const_mul S) (hI.const_mul K), integral_const_mul, integral_const_mul]
