-- Prove2me | solution 1 for LiCriterion.xi_hadamard_genus_one_shifted_linear_coeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:29.862434+00:00
-- url     : https://prove2.me/submissions/c30b0618-e3c7-46eb-8d20-3b39d03a00ae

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


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma xiE1ShiftedProd_one_sub (s : ℂ) :
    xiE1ShiftedProd (1 - s) = xiE1ShiftedProd s := by
  classical
  -- Reindex by `ρ ↦ 1 - ρ`, which negates `(ρ - 1 / 2)` and hence negates the E₁ argument.
  have hterm (ρ : NontrivialZero) :
      Hadamard.weierstrass_E 1
          (((1 - s) - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))
        =
      Hadamard.weierstrass_E 1
          ((s - (1 / 2 : ℂ)) / ((pairedZero ρ).val - (1 / 2 : ℂ))) := by
    -- Reduce to the purely algebraic identity
    --   (2⁻¹ - s)/(ρ - 2⁻¹) = (s - 2⁻¹)/(2⁻¹ - ρ),
    -- then apply congruence.
    have hs' : (1 : ℂ) - s - (2⁻¹ : ℂ) = (2⁻¹ : ℂ) - s := by ring
    have hr' : (1 : ℂ) - (ρ.val : ℂ) - (2⁻¹ : ℂ) = (2⁻¹ : ℂ) - (ρ.val : ℂ) := by ring
    have hs : (2⁻¹ : ℂ) - s = -(s - (2⁻¹ : ℂ)) := by ring
    have hr : (2⁻¹ : ℂ) - (ρ.val : ℂ) = -((ρ.val : ℂ) - (2⁻¹ : ℂ)) := by ring
    -- First simplify the `pairedZero` denominator to `2⁻¹ - ρ`.
    simp only [one_div, pairedZero_val]
    -- Now prove equality of the E₁ arguments and finish by congruence.
    refine congrArg (Hadamard.weierstrass_E 1) ?_
    -- First normalize `1 - s - 2⁻¹` and `1 - ρ - 2⁻¹` to `2⁻¹ - s` and `2⁻¹ - ρ`.
    rw [hs', hr']
    rw [hs, hr]
    calc
      (-(s - (2⁻¹ : ℂ))) / ((ρ.val : ℂ) - (2⁻¹ : ℂ))
          = -((s - (2⁻¹ : ℂ)) / ((ρ.val : ℂ) - (2⁻¹ : ℂ))) := by
              simpa using (neg_div ((ρ.val : ℂ) - (2⁻¹ : ℂ)) (s - (2⁻¹ : ℂ)))
      _ = (s - (2⁻¹ : ℂ)) / (-((ρ.val : ℂ) - (2⁻¹ : ℂ))) := by
              symm
              simpa using (div_neg (a := (s - (2⁻¹ : ℂ))) (b := ((ρ.val : ℂ) - (2⁻¹ : ℂ))))
  -- Now rewrite `xiE1ShiftedProd (1 - s)` pointwise using `hterm`, then reindex back.
  have hreindex :
      xiE1ShiftedProd (1 - s)
        =
        ∏' ρ : NontrivialZero,
          Hadamard.weierstrass_E 1
            ((s - (1 / 2 : ℂ)) / ((pairedZero ρ).val - (1 / 2 : ℂ))) := by
    -- Use `tprod_congr` with the pointwise identity `hterm`.
    simpa [xiE1ShiftedProd] using (tprod_congr (fun ρ : NontrivialZero => hterm ρ))
  -- Reindex the right-hand side back to `xiE1ShiftedProd s`.
  let F : NontrivialZero → ℂ := fun ρ =>
    Hadamard.weierstrass_E 1 ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))
  calc
    xiE1ShiftedProd (1 - s)
        = ∏' ρ : NontrivialZero, F (pairedZero ρ) := by
            -- unfold `F` and use `hreindex`
            simpa [xiE1ShiftedProd, F] using hreindex
    _ = ∏' ρ : NontrivialZero, F ρ := by
          simpa [coe_pairedZeroEquiv] using (pairedZeroEquiv.tprod_eq F)
    _ = xiE1ShiftedProd s := by
          simp [xiE1ShiftedProd, F]
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hhad : xi_hadamard_genus_one_shifted) :
    xi_factorization_shifted_prod := by
  classical
  obtain ⟨a, b, hξ⟩ := hhad
  -- Abbreviate the product part.
  have hEq : ∀ s : ℂ,
      Complex.exp (a + b * s) * xiE1ShiftedProd s =
        Complex.exp (a + b * (1 - s)) * xiE1ShiftedProd s := by
    intro s
    -- Use the functional equation and the symmetry of the shifted product.
    calc
      Complex.exp (a + b * s) * xiE1ShiftedProd s = riemannXi s := by
        simpa [xiE1ShiftedProd] using (hξ s).symm
      _ = riemannXi (1 - s) := (xi_functional_equation s)
      _ = Complex.exp (a + b * (1 - s)) * xiE1ShiftedProd (1 - s) := by
        simpa [xiE1ShiftedProd] using (hξ (1 - s))
      _ = Complex.exp (a + b * (1 - s)) * xiE1ShiftedProd s := by
        simp [xiE1ShiftedProd_one_sub]
  -- `xiE1ShiftedProd 0` is nonzero since ξ(0)=1 / 2 and exp is never zero.
  have hP0_ne : xiE1ShiftedProd (0 : ℂ) ≠ 0 := by
    have hxi0_ne : riemannXi (0 : ℂ) ≠ 0 := by
      -- ξ(0) = 1 / 2
      unfold riemannXi; norm_num
    intro hP0
    have hx0 : riemannXi (0 : ℂ) = Complex.exp a * xiE1ShiftedProd (0 : ℂ) := by
      simpa [xiE1ShiftedProd, mul_zero, add_zero] using (hξ (0 : ℂ))
    have : riemannXi (0 : ℂ) = 0 := by
      simpa [hP0] using hx0
    exact hxi0_ne this
  -- First, `exp b = 1` from the functional equation at `s = 0`.
  have hb_exp : Complex.exp b = 1 := by
    have h0 := hEq (0 : ℂ)
    have h0' : Complex.exp a * xiE1ShiftedProd (0 : ℂ) =
        Complex.exp (a + b) * xiE1ShiftedProd (0 : ℂ) := by
      simpa [mul_zero, sub_zero, xiE1ShiftedProd] using h0
    have ha_eq : Complex.exp a = Complex.exp (a + b) :=
      mul_right_cancel₀ hP0_ne h0'
    have ha_ne : Complex.exp a ≠ 0 := Complex.exp_ne_zero a
    have ha_eq' : Complex.exp a = Complex.exp a * Complex.exp b := by
      calc
        Complex.exp a = Complex.exp (a + b) := ha_eq
        _ = Complex.exp a * Complex.exp b := by simpa using (Complex.exp_add a b)
    have ha_mul : Complex.exp a * (1 : ℂ) = Complex.exp a * Complex.exp b := by
      simpa [mul_one] using ha_eq'
    exact (mul_left_cancel₀ ha_ne ha_mul).symm
  -- Now differentiate at `s = 0` to force `b = 0`.
  have hP_diff : DifferentiableAt ℂ xiE1ShiftedProd (0 : ℂ) := by
    -- From the factorization, `xiE1ShiftedProd s = ξ(s) / exp(a + b*s)`.
    have hP_eq : ∀ s : ℂ, xiE1ShiftedProd s = riemannXi s / Complex.exp (a + b * s) := by
      intro s
      have hexp : Complex.exp (a + b * s) ≠ 0 := Complex.exp_ne_zero _
      have := congrArg (fun t => t / Complex.exp (a + b * s)) (hξ s)
      -- `(exp(..) * P s) / exp(..) = P s`
      simpa [xiE1ShiftedProd, mul_div_cancel_left₀, hexp, mul_assoc] using this.symm
    have hxi_diff : DifferentiableAt ℂ riemannXi (0 : ℂ) := xi_entire.differentiableAt
    have hexp_diff : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (a + b * s)) (0 : ℂ) := by
      fun_prop
    have hexp_ne : Complex.exp (a + b * (0 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hquot_diff :
        DifferentiableAt ℂ (fun s : ℂ => riemannXi s / Complex.exp (a + b * s)) (0 : ℂ) :=
      hxi_diff.div hexp_diff hexp_ne
    -- Rewrite by `hP_eq`.
    have hfun :
        (fun s : ℂ => riemannXi s / Complex.exp (a + b * s)) = xiE1ShiftedProd := by
      funext s
      simpa using (hP_eq s).symm
    simpa [hfun] using hquot_diff
  -- Differentiate the identity `hEq` at `0`.
  have hderiv_eq :
      deriv (fun s : ℂ => Complex.exp (a + b * s) * xiE1ShiftedProd s) (0 : ℂ)
        =
      deriv (fun s : ℂ => Complex.exp (a + b * (1 - s)) * xiE1ShiftedProd s) (0 : ℂ) := by
    have hfun :
        (fun s : ℂ => Complex.exp (a + b * s) * xiE1ShiftedProd s)
          =
        (fun s : ℂ => Complex.exp (a + b * (1 - s)) * xiE1ShiftedProd s) := by
      funext s; exact hEq s
    rw [hfun]
  -- Expand both derivatives using the product rule and simplify.
  have hdiff_exp1 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (a + b * s)) (0 : ℂ) := by
    fun_prop
  have hdiff_exp2 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (a + b * (1 - s))) (0 : ℂ) := by
    fun_prop
  have hderiv_mul1 :
      deriv (fun s : ℂ => Complex.exp (a + b * s) * xiE1ShiftedProd s) (0 : ℂ)
        =
      deriv (fun s : ℂ => Complex.exp (a + b * s)) (0 : ℂ) * xiE1ShiftedProd (0 : ℂ)
        + Complex.exp (a + b * (0 : ℂ)) * deriv xiE1ShiftedProd (0 : ℂ) := by
    simpa using
      (deriv_fun_mul (c := fun s : ℂ => Complex.exp (a + b * s)) (d := xiE1ShiftedProd)
        (x := (0 : ℂ)) hdiff_exp1 hP_diff)
  have hderiv_mul2 :
      deriv (fun s : ℂ => Complex.exp (a + b * (1 - s)) * xiE1ShiftedProd s) (0 : ℂ)
        =
      deriv (fun s : ℂ => Complex.exp (a + b * (1 - s))) (0 : ℂ) * xiE1ShiftedProd (0 : ℂ)
        + Complex.exp (a + b * (1 - (0 : ℂ))) * deriv xiE1ShiftedProd (0 : ℂ) := by
    simpa using
      (deriv_fun_mul (c := fun s : ℂ => Complex.exp (a + b * (1 - s))) (d := xiE1ShiftedProd)
        (x := (0 : ℂ)) hdiff_exp2 hP_diff)
  -- Compute the two exponential derivatives at 0.
  have hderiv_exp1 :
      deriv (fun s : ℂ => Complex.exp (a + b * s)) (0 : ℂ) = Complex.exp a * b := by
    have hinner :
        HasDerivAt (fun s : ℂ => a + b * s) b (0 : ℂ) := by
      have hmul : HasDerivAt (fun s : ℂ => b * s) b (0 : ℂ) := by
        -- rewrite `b*s` as `s*b`
        simpa [mul_comm] using (hasDerivAt_mul_const (x := (0 : ℂ)) b)
      -- Add the constant `a` on the left.
      simpa [add_assoc, add_comm, add_left_comm] using (hmul.const_add a)
    simpa [mul_zero, add_zero, mul_assoc] using (hinner.cexp.deriv)
  have hderiv_exp2 :
      deriv (fun s : ℂ => Complex.exp (a + b * (1 - s))) (0 : ℂ) = Complex.exp (a + b) * (-b) := by
    have hinner :
        HasDerivAt (fun s : ℂ => a + b * (1 - s)) (-b) (0 : ℂ) := by
      -- Rewrite `a + b*(1-s) = (a+b) + (-b)*s` and apply `const_add`.
      have hmul : HasDerivAt (fun s : ℂ => (-b) * s) (-b) (0 : ℂ) := by
        simpa [mul_comm] using (hasDerivAt_mul_const (x := (0 : ℂ)) (-b))
      have hrewrite :
          (fun s : ℂ => a + b * (1 - s)) = fun s : ℂ => (a + b) + (-b) * s := by
        funext s; ring
      have hadd : HasDerivAt (fun s : ℂ => (a + b) + (-b) * s) (-b) (0 : ℂ) := by
        simpa [add_assoc, add_comm, add_left_comm] using (hmul.const_add (a + b))
      simpa [hrewrite] using hadd
    simpa [mul_assoc] using (hinner.cexp.deriv)
  -- Use `exp b = 1` to simplify `exp (a + b)` to `exp a`.
  have hexp_ab : Complex.exp (a + b) = Complex.exp a := by
    calc
      Complex.exp (a + b) = Complex.exp a * Complex.exp b := by rw [Complex.exp_add]
      _ = Complex.exp a := by simp [hb_exp]
  -- Finish: cancel the common `deriv xiE1ShiftedProd 0` term and solve for `b = 0`.
  have hb_zero : b = 0 := by
    have hmain := hderiv_eq
    -- Expand both sides and rewrite the exponential derivatives.
    rw [hderiv_mul1, hderiv_mul2, hderiv_exp1, hderiv_exp2, hexp_ab] at hmain
    -- Normalize the remaining explicit evaluation at `0`.
    rw [sub_zero, mul_one, hexp_ab] at hmain
    -- After simplification, `hmain` already compares the `b`-terms; rewrite the right-hand side
    -- as `(exp a * (-b)) * P0`.
    have hcancel :
        (Complex.exp a * b) * xiE1ShiftedProd (0 : ℂ)
          =
        (Complex.exp a * (-b)) * xiE1ShiftedProd (0 : ℂ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul, mul_neg] using hmain
    have ha_ne : Complex.exp a ≠ 0 := Complex.exp_ne_zero a
    have hb_eq_neg : b = -b := by
      -- Cancel `xiE1ShiftedProd 0` and then `exp a`.
      have h1 : Complex.exp a * b = Complex.exp a * (-b) :=
        mul_right_cancel₀ hP0_ne (by simpa [mul_assoc] using hcancel)
      exact mul_left_cancel₀ ha_ne h1
    -- Conclude `b = 0` from `b = -b`.
    have hb_add : b + b = 0 := (eq_neg_iff_add_eq_zero).1 hb_eq_neg
    have hb2 : (2 : ℂ) * b = 0 := by
      simpa [two_mul] using hb_add
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hb2).resolve_left htwo
  -- With `b = 0`, the factorization has no linear term.
  refine ⟨a, ?_⟩
  intro s
  simpa [xiE1ShiftedProd, hb_zero] using hξ s
end LiCriterion
