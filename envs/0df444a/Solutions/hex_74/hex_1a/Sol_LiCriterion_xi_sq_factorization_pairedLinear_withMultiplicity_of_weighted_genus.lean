-- Prove2me | solution 1 for LiCriterion.xi_sq_factorization_pairedLinear_withMultiplicity_of_weighted_genus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:15.089491+00:00
-- url     : https://prove2.me/submissions/493aef33-8c9f-43e9-8d81-48949cd4973b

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
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_98.hex_f6.Thm_LiCriterion_summable_inv_norm_sq_zeros_with_multiplicity_of_weighted_genus
import Theorems.hex_e3.hex_26.Thm_LiCriterion_xiE1ProdWithMultiplicity_sq_eq_exp_mul_tprod_xiPairedLinearFactor_of_genus_one
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma xiPairedLinearFactor_one_sub (ρ : NontrivialZero) (s : ℂ) :
    xiPairedLinearFactor ρ (1 - s) = xiPairedLinearFactor ρ s := by
  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
  have hρ1 : (1 : ℂ) - ρ.val ≠ 0 := sub_ne_zero.mpr (NontrivialZero.ne_one ρ).symm
  simp [xiPairedLinearFactor, pairedZero_val]
  field_simp [hρ0, hρ1]
  ring
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ∃ b₂ : ℂ, ∀ s : ℂ,
      (riemannXi s) ^ 2 =
        Complex.exp b₂ * ∏' i : XiZeroWithMultiplicity, xiPairedLinearFactor i.1 s := by
  classical
  obtain ⟨a, b, hξ⟩ := hhad
  have hsigma_genus := summable_inv_norm_sq_zeros_with_multiplicity_of_weighted_genus hgenus
  let c : ℂ :=
    (2 : ℂ) * a +
      ∑' i : XiZeroWithMultiplicity, (1 : ℂ) / (i.1.val * (pairedZero i.1).val)
  let d : ℂ := (2 : ℂ) * b
  let P : ℂ → ℂ := fun s => ∏' i : XiZeroWithMultiplicity, xiPairedLinearFactor i.1 s
  have hP :
      ∀ s : ℂ, (riemannXi s) ^ 2 = Complex.exp (c * s + d) * P s := by
    intro s
    calc
      (riemannXi s) ^ 2
          = (Complex.exp (a * s + b) * xiE1ProdWithMultiplicity s) ^ 2 := by rw [hξ s]
      _ = (Complex.exp (a * s + b)) ^ 2 * (xiE1ProdWithMultiplicity s) ^ 2 := by
            simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
      _ = Complex.exp ((2 : ℂ) * (a * s + b)) * (xiE1ProdWithMultiplicity s) ^ 2 := by
            rw [pow_two, ← Complex.exp_add]
            ring_nf
      _ = Complex.exp ((2 : ℂ) * (a * s + b)) *
            (Complex.exp
                (s * ∑' i : XiZeroWithMultiplicity,
                  (1 : ℂ) / (i.1.val * (pairedZero i.1).val)) * P s) := by
            rw [xiE1ProdWithMultiplicity_sq_eq_exp_mul_tprod_xiPairedLinearFactor_of_genus_one
              hsigma_genus]
      _ = (Complex.exp ((2 : ℂ) * (a * s + b)) *
            Complex.exp
              (s * ∑' i : XiZeroWithMultiplicity,
                (1 : ℂ) / (i.1.val * (pairedZero i.1).val))) * P s := by
            ring
      _ = Complex.exp
            (((2 : ℂ) * (a * s + b)) +
              s * ∑' i : XiZeroWithMultiplicity,
                (1 : ℂ) / (i.1.val * (pairedZero i.1).val)) * P s := by
            rw [← Complex.exp_add]
      _ = Complex.exp (c * s + d) * P s := by
            have harg :
                ((2 : ℂ) * (a * s + b)) +
                    s * ∑' i : XiZeroWithMultiplicity,
                      (1 : ℂ) / (i.1.val * (pairedZero i.1).val)
                  =
                c * s + d := by
              simp [c, d]
              ring
            rw [harg]
  have hP_one_sub : ∀ s : ℂ, P (1 - s) = P s := by
    intro s
    refine tprod_congr ?_
    intro i
    simpa [P] using xiPairedLinearFactor_one_sub i.1 s
  have hsymm :
      ∀ s : ℂ, Complex.exp (c * s + d) * P s = Complex.exp (c * (1 - s) + d) * P s := by
    intro s
    calc
      Complex.exp (c * s + d) * P s = (riemannXi s) ^ 2 := by
            simpa [P] using (hP s).symm
      _ = (riemannXi (1 - s)) ^ 2 := by
            rw [xi_functional_equation]
      _ = Complex.exp (c * (1 - s) + d) * P (1 - s) := by
            simpa [P] using hP (1 - s)
      _ = Complex.exp (c * (1 - s) + d) * P s := by rw [hP_one_sub]
  have hxi0 : riemannXi (0 : ℂ) ≠ 0 := by
    unfold riemannXi
    norm_num
  have hP0 : P 0 ≠ 0 := by
    intro hPzero
    have hxi0sq : (riemannXi (0 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hxi0
    have h0 := hP 0
    rw [hPzero, mul_zero] at h0
    exact hxi0sq h0
  let F : ℂ → ℂ := fun s => Complex.exp (c * s + d)
  let G : ℂ → ℂ := fun s => Complex.exp (c * (1 - s) + d)
  have hFG : ∀ s : ℂ, F s * P s = G s * P s := by
    intro s
    simpa [F, G] using hsymm s
  have hFP_eq : F 0 = G 0 := by
    simpa using (mul_right_cancel₀ hP0 (hFG 0))
  have hP_eq :
      P = fun s : ℂ => Complex.exp (-(c * s + d)) * (riemannXi s) ^ 2 := by
    funext s
    calc
      P s = 1 * P s := by simp
      _ = (Complex.exp (-(c * s + d)) * Complex.exp (c * s + d)) * P s := by
            have hexp :
                Complex.exp (-(c * s + d)) * Complex.exp (c * s + d) = (1 : ℂ) := by
              rw [← Complex.exp_add]
              have : -(c * s + d) + (c * s + d) = (0 : ℂ) := by ring
              rw [this]
              simp
            rw [hexp]
      _ = Complex.exp (-(c * s + d)) * (Complex.exp (c * s + d) * P s) := by ring
      _ = Complex.exp (-(c * s + d)) * (riemannXi s) ^ 2 := by rw [← hP s]
  have hF_inner_diff : DifferentiableAt ℂ (fun s : ℂ => c * s + d) 0 := by
    exact
      DifferentiableAt.add
        ((differentiableAt_const (c := c)).mul differentiableAt_id)
        (differentiableAt_const (c := d))
  have hG_inner_diff : DifferentiableAt ℂ (fun s : ℂ => c * (1 - s) + d) 0 := by
    exact
      DifferentiableAt.add
        ((differentiableAt_const (c := c)).mul
          (DifferentiableAt.sub (differentiableAt_const (c := (1 : ℂ))) differentiableAt_id))
        (differentiableAt_const (c := d))
  have hP_diff : DifferentiableAt ℂ P 0 := by
    rw [hP_eq]
    exact hF_inner_diff.neg.cexp.mul ((xi_entire.pow 2).differentiableAt)
  have hF_diff : DifferentiableAt ℂ F 0 := hF_inner_diff.cexp
  have hG_diff : DifferentiableAt ℂ G 0 := hG_inner_diff.cexp
  have hF_deriv : deriv F 0 = F 0 * c := by
    have hmul : deriv (fun s : ℂ => c * s) 0 = c := by
      simp
    have hinner : deriv (fun s : ℂ => c * s + d) 0 = c := by
      have h := deriv_add_const (f := fun s : ℂ => c * s) (c := d) (x := (0 : ℂ))
      rw [hmul] at h
      exact h
    calc
      deriv F 0 = Complex.exp (c * (0 : ℂ) + d) * deriv (fun s : ℂ => c * s + d) 0 := by
            simpa [F] using (deriv_cexp (f := fun s : ℂ => c * s + d) (x := (0 : ℂ)) hF_inner_diff)
      _ = F 0 * c := by simp [F, hinner]
  have hG_deriv : deriv G 0 = G 0 * (-c) := by
    have hsub : deriv (fun s : ℂ => (1 : ℂ) - s) 0 = (-1 : ℂ) := by
      simp
    have hmul : deriv (fun s : ℂ => c * (1 - s)) 0 = -c := by
      calc
        deriv (fun s : ℂ => c * (1 - s)) 0 = c * deriv (fun s : ℂ => (1 : ℂ) - s) 0 := by
          exact deriv_const_mul c
            ((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id)
        _ = -c := by simp [hsub]
    have hinner : deriv (fun s : ℂ => c * (1 - s) + d) 0 = -c := by
      have h := deriv_add_const (f := fun s : ℂ => c * (1 - s)) (c := d) (x := (0 : ℂ))
      rw [hmul] at h
      exact h
    calc
      deriv G 0 = Complex.exp (c * ((1 : ℂ) - (0 : ℂ)) + d) *
            deriv (fun s : ℂ => c * (1 - s) + d) 0 := by
              simpa [G] using
                (deriv_cexp (f := fun s : ℂ => c * (1 - s) + d) (x := (0 : ℂ)) hG_inner_diff)
      _ = G 0 * (-c) := by simp [G, hinner]
  have hderiv_eq :
      deriv (fun s : ℂ => F s * P s) 0 = deriv (fun s : ℂ => G s * P s) 0 := by
    simpa using congrArg (fun f : ℂ → ℂ => deriv f 0) (funext hFG)
  have hmain : (F 0 * ((2 : ℂ) * c)) * P 0 = 0 := by
    have hleft :
        deriv (fun s : ℂ => F s * P s) 0 = deriv F 0 * P 0 + F 0 * deriv P 0 := by
      simpa [Pi.mul_def] using (deriv_mul hF_diff hP_diff)
    have hright :
        deriv (fun s : ℂ => G s * P s) 0 = deriv G 0 * P 0 + G 0 * deriv P 0 := by
      simpa [Pi.mul_def] using (deriv_mul hG_diff hP_diff)
    calc
      (F 0 * ((2 : ℂ) * c)) * P 0
          =
        (deriv F 0 * P 0 + F 0 * deriv P 0) - (deriv G 0 * P 0 + G 0 * deriv P 0) := by
            rw [hF_deriv, hG_deriv, hFP_eq]
            ring
      _ = (deriv (fun s : ℂ => F s * P s) 0) - (deriv (fun s : ℂ => G s * P s) 0) := by
            rw [hleft, hright]
      _ = 0 := by rw [hderiv_eq]; ring
  have hF0_ne : F 0 ≠ 0 := by
    simp [F]
  have hc_two : (2 : ℂ) * c = 0 := by
    have hmain' : ((2 : ℂ) * c) * (F 0 * P 0) = 0 := by
      calc
        ((2 : ℂ) * c) * (F 0 * P 0) = (F 0 * ((2 : ℂ) * c)) * P 0 := by ring
        _ = 0 := hmain
    have hFP_ne : F 0 * P 0 ≠ 0 := mul_ne_zero hF0_ne hP0
    exact (mul_eq_zero.mp hmain').resolve_right hFP_ne
  have hc_zero : c = 0 := by
    rcases mul_eq_zero.mp hc_two with htwo | hc
    · norm_num at htwo
    · exact hc
  refine ⟨d, ?_⟩
  intro s
  simpa [c, d, P, hc_zero] using hP s
end LiCriterion
