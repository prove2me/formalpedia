-- Prove2me | solution 1 for LiCriterion.deriv_xiPairedLinearFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:59.37118+00:00
-- url     : https://prove2.me/submissions/27f4176d-2269-4b85-a698-cd85c6fc1347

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
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_25.hex_92.Thm_LiCriterion_xiPairedLinearFactor_sub_one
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
    deriv (xiPairedLinearFactor ρ) s =
      (2 * s - 1) / (ρ.val * (pairedZero ρ).val) := by
  have hrepr :
      xiPairedLinearFactor ρ =
        fun w : ℂ => 1 + (w * (w - 1)) / (ρ.val * (pairedZero ρ).val) := by
    funext w
    calc
      xiPairedLinearFactor ρ w = (xiPairedLinearFactor ρ w - 1) + 1 := by ring
      _ = w * (w - 1) / (ρ.val * (pairedZero ρ).val) + 1 := by
            rw [xiPairedLinearFactor_sub_one]
      _ = 1 + (w * (w - 1)) / (ρ.val * (pairedZero ρ).val) := by ring
  let c : ℂ := (ρ.val * (pairedZero ρ).val)⁻¹
  have hrepr' :
      (fun w : ℂ => 1 + (w * (w - 1)) / (ρ.val * (pairedZero ρ).val))
        =
      (fun w : ℂ => 1 + (w * (w - 1)) * c) := by
    funext w
    simp [c, div_eq_mul_inv]
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => w * (w - 1)) s := by
    exact differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const (c := (1 : ℂ))))
  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
  have hpair0 : ((pairedZero ρ).val : ℂ) ≠ 0 := NontrivialZero.ne_zero (pairedZero ρ)
  have hderiv :
      deriv (fun w : ℂ => w * (w - 1)) s = (1 : ℂ) * (s - 1) + s * (1 : ℂ) := by
    have hdiff' : DifferentiableAt ℂ (fun w : ℂ => w - 1) s := by
      exact differentiableAt_id.sub (differentiableAt_const (c := (1 : ℂ)))
    have hm := deriv_mul differentiableAt_id hdiff'
    simp
  rw [hrepr, hrepr']
  calc
    deriv (fun w : ℂ => 1 + (w * (w - 1)) * c) s
        = deriv (fun w : ℂ => (w * (w - 1)) * c) s := by
            have h :=
              deriv_const_add (c := (1 : ℂ))
                (f := fun w : ℂ => (w * (w - 1)) * c) (x := s)
            exact h
    _ = deriv (fun w : ℂ => w * (w - 1)) s * c := by
          exact deriv_mul_const hdiff c
    _ = ((1 : ℂ) * (s - 1) + s * (1 : ℂ)) * c := by rw [hderiv]
    _ = (2 * s - 1) / (ρ.val * (pairedZero ρ).val) := by
          have hsimp : ((1 : ℂ) * (s - 1) + s * (1 : ℂ)) = 2 * s - 1 := by ring
          rw [hsimp]
          change (2 * s - 1) * ((ρ.val * (pairedZero ρ).val)⁻¹) =
            (2 * s - 1) / (ρ.val * (pairedZero ρ).val)
          rw [div_eq_mul_inv]
end LiCriterion
