-- Prove2me | solution 1 for LiCriterion.taylorCoeff_xiPairedFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:36.510123+00:00
-- url     : https://prove2.me/submissions/d7f9c85b-4569-4fab-89ba-f6ad1906dce2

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
import Theorems.hex_91.hex_77.Thm_LiCriterion_phi_eq
import Theorems.hex_7d.hex_a2.Thm_LiCriterion_taylorCoeff_finite_Li
import Theorems.hex_1e.hex_2b.Thm_LiCriterion_NontrivialZero_ne_half
import Theorems.hex_04.hex_38.Thm_LiCriterion_taylorCoeff_const_mul
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma xiPairedFactor_eq_const_mul_pairLinear [Fact xi_factorization_shifted_prod]
    (ρ : NontrivialZero) (s : ℂ) :
    xiPairedFactor ρ s =
      (-(ρ.val * (pairedZero ρ).val) / (ρ.val - (1 / 2 : ℂ)) ^ 2) *
        ((1 - s / ρ.val) * (1 - s / (pairedZero ρ).val)) := by
  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
  have hρ1 : (ρ.val : ℂ) ≠ 1 := NontrivialZero.ne_one ρ
  have hρhalf : (ρ.val : ℂ) - (1 / 2 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (NontrivialZero.ne_half ρ)
  have h1ρ : (1 - (ρ.val : ℂ)) ≠ 0 := sub_ne_zero.mpr hρ1.symm
  -- Unfold and clear denominators.
  classical
  simp only [xiPairedFactor, pairedZero_val, div_pow]
  have hpoly : (1 - (ρ.val : ℂ) * 4 + (ρ.val : ℂ) ^ 2 * 4) ≠ 0 := by
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    -- `1 - 4ρ + 4ρ^2 = 4*(ρ - 1 / 2)^2`.
    have hpoly_eq : (1 - (ρ.val : ℂ) * 4 + (ρ.val : ℂ) ^ 2 * 4) =
        (4 : ℂ) * ((ρ.val : ℂ) - (1 / 2 : ℂ)) ^ 2 := by ring
    -- The right-hand side is nonzero since `ρ ≠ 1 / 2`.
    refine ne_of_eq_of_ne hpoly_eq ?_
    exact mul_ne_zero h4 (pow_ne_zero 2 hρhalf)
  field_simp [hρ0, h1ρ, hρhalf, hpoly]
  ring_nf
  field_simp [hpoly]
  ring_nf
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution [Fact xi_factorization_shifted_prod] (ρ : NontrivialZero) (n : ℕ) :
    taylorCoeff (xiPairedFactor ρ) n = liPairedSummand n ρ := by
  classical
  let c : ℂ :=
    (-(ρ.val * (pairedZero ρ).val) / (ρ.val - (1 / 2 : ℂ)) ^ 2)
  have hc : c ≠ 0 := by
    have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
    have hρhalf : (ρ.val : ℂ) - (1 / 2 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (NontrivialZero.ne_half ρ)
    have hpair0 : (pairedZero ρ).val ≠ 0 := NontrivialZero.ne_zero (pairedZero ρ)
    have hnum : -(ρ.val * (pairedZero ρ).val) ≠ 0 := by
      simpa [neg_eq_zero] using mul_ne_zero hρ0 hpair0
    have hden : (ρ.val - (1 / 2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hρhalf
    simpa [c] using (div_ne_zero hnum hden)
  have hxi :
      xiPairedFactor ρ = fun s =>
        c * ((1 - s / ρ.val) * (1 - s / (pairedZero ρ).val)) := by
    funext s
    simpa [c] using (xiPairedFactor_eq_const_mul_pairLinear ρ s)
  have htaylor_const :
      taylorCoeff (fun s => c * ((1 - s / ρ.val) * (1 - s / (pairedZero ρ).val))) n
        =
      taylorCoeff (fun s => (1 - s / ρ.val) * (1 - s / (pairedZero ρ).val)) n := by
    simpa using
      (taylorCoeff_const_mul
        (c := c) (hc := hc) (f := fun s => (1 - s / ρ.val) * (1 - s / (pairedZero ρ).val))
        (n := n))
  let S : Finset ℂ := {ρ.val, (pairedZero ρ).val}
  have hne : (ρ.val : ℂ) ≠ (pairedZero ρ).val := by
    intro h
    have h' : (ρ.val : ℂ) = 1 - (ρ.val : ℂ) := by simpa [pairedZero_val] using h
    have h2 : (2 : ℂ) * (ρ.val : ℂ) = 1 := by
      have := congrArg (fun z => z + (ρ.val : ℂ)) h'
      simpa [two_mul, add_assoc, add_left_comm, add_comm] using this
    have h2' : (ρ.val : ℂ) * (2 : ℂ) = 1 := by simpa [mul_comm] using h2
    have : (ρ.val : ℂ) = (1 / 2 : ℂ) :=
      (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2 h2'
    exact (NontrivialZero.ne_half ρ) this
  have hS0 : (0 : ℂ) ∉ S := by
    have h0pair : (0 : ℂ) ≠ 1 - (ρ.val : ℂ) :=
      (sub_ne_zero.mpr (NontrivialZero.ne_one ρ).symm).symm
    simp [S, (NontrivialZero.ne_zero ρ).symm, h0pair]
  have hS1 : ∀ x ∈ S, x ≠ (1 : ℂ) := by
    intro x hx
    have hx' : x = ρ.val ∨ x = (pairedZero ρ).val := by
      simpa [S] using hx
    rcases hx' with rfl | rfl
    · exact NontrivialZero.ne_one ρ
    · simpa [pairedZero_val] using NontrivialZero.ne_one (pairedZero ρ)
  have hfinite :
      taylorCoeff (fun s : ℂ => ∏ x ∈ S, (1 - s / x)) n
        = ∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))) := by
    have hphiS :
        phi (fun s : ℂ => ∏ x ∈ S, (1 - s / x))
          =
        (fun z : ℂ => ∏ x ∈ S, (1 + -((1 + -z)⁻¹ / x))) := by
      funext z
      simp [phi, one_div, sub_eq_add_neg]
    have hfin :=
      (taylorCoeff_finite_Li (S := S) hS0 n (by intro x hx; exact hS1 x hx))
    simpa [taylorCoeff, hphiS, sub_eq_add_neg, phi_eq] using hfin
  have hprod :
      (fun s : ℂ => (1 - s / ρ.val) * (1 - s / (pairedZero ρ).val))
        =
      fun s : ℂ => ∏ x ∈ S, (1 - s / x) := by
    funext s
    have hR :
        (∏ x ∈ S, (1 - s / x)) = (1 - s / ρ.val) * (1 - s / (pairedZero ρ).val) := by
      -- Expand the 2-element finset product.
      simpa [S] using
        (Finset.prod_pair (f := fun x : ℂ => 1 - s / x) (a := ρ.val) (b := (pairedZero ρ).val)
          hne)
    simpa using hR.symm
  calc
    taylorCoeff (xiPairedFactor ρ) n
        = taylorCoeff (fun s => c * ((1 - s / ρ.val) * (1 - s / (pairedZero ρ).val))) n := by
            simp [hxi]
    _ = taylorCoeff (fun s => (1 - s / ρ.val) * (1 - s / (pairedZero ρ).val)) n := htaylor_const
    _ = taylorCoeff (fun s : ℂ => ∏ x ∈ S, (1 - s / x)) n := by
          simpa using congrArg (fun g => taylorCoeff g n) hprod
    _ = ∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))) := hfinite
    _ = liPairedSummand n ρ := by
          have hsum :
              (∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))))
                = liSummand n (pairedZero ρ) + liSummand n ρ := by
            have hsum_pair :
                (∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))))
                  =
                (1 - (1 - 1 / ρ.val) ^ (-(n + 1 : ℤ)))
                  + (1 - (1 - 1 / (pairedZero ρ).val) ^ (-(n + 1 : ℤ))) := by
              simpa [S] using
                (Finset.sum_pair
                  (f := fun x : ℂ => (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))))
                  (a := ρ.val) (b := (pairedZero ρ).val) hne)
            simpa [liSummand, add_comm] using hsum_pair
          simpa [liPairedSummand, add_comm] using hsum
end LiCriterion
