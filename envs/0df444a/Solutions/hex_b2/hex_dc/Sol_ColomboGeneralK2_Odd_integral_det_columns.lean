-- Prove2me | solution 1 for ColomboGeneralK2.Odd.integral_det_columns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:27.1241+00:00
-- url     : https://prove2.me/submissions/9d9d6b28-728e-4bb0-9d3e-ce33bd7d29d3

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → n → Real → Real)
    (hf : ∀ i j, Integrable (f i j)) :
    (∫ z : n → Real,
        Matrix.det (fun i j ↦ f i j (z j))
        ∂(Measure.pi fun _ : n ↦ (volume : Measure Real))) =
      Matrix.det (fun i j ↦ ∫ t : Real, f i j t) := by
  classical
  calc
    (∫ z : n → Real,
        Matrix.det (fun i j ↦ f i j (z j))
        ∂(Measure.pi fun _ : n ↦ (volume : Measure Real))) =
        ∫ z : n → Real,
          ∑ σ : Equiv.Perm n,
            ((σ.sign : Int) : Real) * ∏ j, f (σ j) j (z j)
          ∂(Measure.pi fun _ : n ↦ (volume : Measure Real)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact Matrix.det_apply' _
    _ = ∑ σ : Equiv.Perm n,
        ∫ z : n → Real,
          ((σ.sign : Int) : Real) * ∏ j, f (σ j) j (z j)
          ∂(Measure.pi fun _ : n ↦ (volume : Measure Real)) := by
      rw [integral_finsetSum Finset.univ]
      intro σ hσ
      exact (Integrable.fintype_prod (fun j ↦ hf (σ j) j)).const_mul
        ((σ.sign : Int) : Real)
    _ = ∑ σ : Equiv.Perm n,
        ((σ.sign : Int) : Real) * ∏ j, ∫ t : Real, f (σ j) j t := by
      apply Fintype.sum_congr
      intro σ
      rw [integral_const_mul, integral_fintype_prod_eq_prod]
    _ = Matrix.det (fun i j ↦ ∫ t : Real, f i j t) := by
      exact (Matrix.det_apply' (Matrix.of fun i j ↦ ∫ t : Real, f i j t)).symm
end ColomboGeneralK2.Odd
