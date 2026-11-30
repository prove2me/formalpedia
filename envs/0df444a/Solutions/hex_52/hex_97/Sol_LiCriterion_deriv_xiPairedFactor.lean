-- Prove2me | solution 1 for LiCriterion.deriv_xiPairedFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:20.564802+00:00
-- url     : https://prove2.me/submissions/be6ebc58-75fe-43cc-b49a-f33a515b7ae6

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (ρ : NontrivialZero) (s : ℂ) :
    deriv (xiPairedFactor ρ) s =
      -(2 : ℂ) * ((s - (1 / 2 : ℂ)) / ((ρ.val - (1 / 2 : ℂ)) ^ 2)) := by
  classical
  unfold xiPairedFactor
  -- abbreviate the inner affine map
  let h : ℂ → ℂ := fun s : ℂ => (s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))
  have hdiff : DifferentiableAt ℂ h s := by
    dsimp [h]
    exact (differentiableAt_id.sub (differentiableAt_const (c := (1 / 2 : ℂ)))).div_const _
  have hderiv : deriv h s = (1 : ℂ) / (ρ.val - (1 / 2 : ℂ)) := by
    have h' :=
      (deriv_div_const (c := fun s : ℂ => s - (1 / 2 : ℂ)) (d := (ρ.val - (1 / 2 : ℂ))) (x := s))
    -- `deriv (fun s => s - 1 / 2) = 1`
    convert h' using 1
    simp
  have hpow : deriv (fun s : ℂ => (h s) ^ 2) s = (2 : ℂ) * h s * deriv h s := by
    simpa [pow_two, Pi.mul_def] using (deriv_pow (f := h) (x := s) hdiff 2)
  have hsub : deriv (fun s : ℂ => (1 : ℂ) - (h s) ^ 2) s = -deriv (fun s : ℂ => (h s) ^ 2) s := by
    simp
  have hmul : h s * deriv h s = (s - (1 / 2 : ℂ)) / ((ρ.val - (1 / 2 : ℂ)) ^ 2) := by
    -- substitute and simplify
    simp [h, div_eq_mul_inv, pow_two, mul_left_comm, mul_comm]
  calc
    deriv (fun s : ℂ => (1 : ℂ) - (h s) ^ 2) s
        = -deriv (fun s : ℂ => (h s) ^ 2) s := hsub
    _ = -((2 : ℂ) * h s * deriv h s) := by simp [hpow]
    _ = -((2 : ℂ) * ((s - (1 / 2 : ℂ)) / ((ρ.val - (1 / 2 : ℂ)) ^ 2))) := by
          simpa [mul_assoc] using congrArg (fun z : ℂ => -((2 : ℂ) * z)) hmul
    _ = -(2 : ℂ) * ((s - (1 / 2 : ℂ)) / ((ρ.val - (1 / 2 : ℂ)) ^ 2)) := by
          ring
end LiCriterion
