-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rootShiftedTailAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:22.403618+00:00
-- url     : https://prove2.me/submissions/8b42e7e0-1ba4-4a54-a69d-b9a5786a20d8

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ q r b y : ℝ) (hδ : 0 < δ) (hq : 0 ≤ q) (hr : 0 < r) (hyb : y ≤ b)
    (hrψ : X.ψ r-q = δ*r) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    tailLaplace (fun z => deriv W (z-y)) r b =
      Real.exp (-r*y)*tailLaplace (deriv W) r (b-y) := by
  have hqr : q < X.ψ r := by linarith [mul_pos hδ hr]
  have hI : IntegrableOn (fun y => Real.exp (-r*y)*W y) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hqr).1
  have hc : 0 ≤ b-y := sub_nonneg.mpr hyb
  have hD := (Bridges.scaleDerivativeTailFormula X hX q hq W hW (b-y) r hc hr
    (hI.mono_set (Ioi_subset_Ioi hc))).1
  have h' : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi (-y+b)) := by
    rwa [add_comm,← sub_eq_add_neg]
  have he := (Bridges.translateTailLaplace (deriv W) r (-y) b h').2
  simpa only [sub_eq_add_neg,add_comm,mul_neg,neg_mul] using he
