-- Prove2me | solution 1 for LiCriterion.xiPairedFactor_phi_ne_zero_of_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:29:53.010931+00:00
-- url     : https://prove2.me/submissions/7c867cf2-a8c3-4faf-99b4-32a70db7acdf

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
theorem _root_.solution {z : ℂ}
    (hz1 : z ≠ (1 : ℂ))
    (hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ))
    (ρ : NontrivialZero) :
    xiPairedFactor ρ (1 / (1 - z)) ≠ 0 := by
  intro h0
  have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  -- Work directly from the definition of `xiPairedFactor` to avoid extra global hypotheses.
  set s : ℂ := (1 / (1 - z) : ℂ)
  have hx : (((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) ^ 2) = (1 : ℂ) := by
    have h0' :
        (1 : ℂ) - (((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) ^ 2) = 0 := by
      simpa [xiPairedFactor, s] using h0
    have : (1 : ℂ) = (((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) ^ 2) :=
      sub_eq_zero.mp h0'
    simpa using this.symm
  have hden : (ρ.val : ℂ) - (1 / 2 : ℂ) ≠ 0 := by
    intro hden0
    have hx_mul :
        ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) *
            ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) = (1 : ℂ) := by
      simpa [pow_two] using hx
    have hx_mul0 :
        ((s - (1 / 2 : ℂ)) / (0 : ℂ)) * ((s - (1 / 2 : ℂ)) / (0 : ℂ)) = (1 : ℂ) := by
      -- Avoid `simp` rewriting the goal to `False`; we only rewrite the denominator.
      have hx_mul0' := hx_mul
      rwa [hden0] at hx_mul0'
    have : (0 : ℂ) = (1 : ℂ) := by
      rwa [div_zero, zero_mul] at hx_mul0
    exact zero_ne_one this
  have hs : s = ρ.val ∨ s = (pairedZero ρ).val := by
    have hx' :
        ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) = 1 ∨
          ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) = -1 := (sq_eq_one_iff).1 hx
    rcases hx' with hx' | hx'
    · left
      have hsub : (s - (1 / 2 : ℂ)) = (ρ.val : ℂ) - (1 / 2 : ℂ) :=
        (div_eq_one_iff_eq hden).1 hx'
      have := congrArg (fun t : ℂ => t + (1 / 2 : ℂ)) hsub
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    · right
      have hsub : (s - (1 / 2 : ℂ)) = (-1 : ℂ) * ((ρ.val : ℂ) - (1 / 2 : ℂ)) :=
        (div_eq_iff hden).1 hx'
      have hsub' : (s - (1 / 2 : ℂ)) = -((ρ.val : ℂ) - (1 / 2 : ℂ)) := by
        simpa using hsub
      have hplus : s = -((ρ.val : ℂ) - (1 / 2 : ℂ)) + (1 / 2 : ℂ) := by
        have := congrArg (fun t : ℂ => t + (1 / 2 : ℂ)) hsub'
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have : s = (1 : ℂ) - ρ.val := by
        calc
          s = -((ρ.val : ℂ) - (1 / 2 : ℂ)) + (1 / 2 : ℂ) := hplus
          _ = (1 : ℂ) - ρ.val := by ring
      simpa [pairedZero_val] using this
  rcases hs with hs | hs
  · -- `1/(1-z) = ρ` gives the forbidden point `z = 1 - 1 / ρ`.
    have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
    have h1 : (ρ.val : ℂ) * ((1 : ℂ) - z) = 1 := by
      -- rewrite `ρ` as `1/(1-z)` and clear denominators
      have : (ρ.val : ℂ) = (1 : ℂ) / ((1 : ℂ) - z) := by
        simpa [s] using hs.symm
      -- multiply both sides by `(1-z)`
      calc
        (ρ.val : ℂ) * ((1 : ℂ) - z) = ((1 : ℂ) / ((1 : ℂ) - z)) * ((1 : ℂ) - z) := by
          rw [this]
        _ = 1 := by
          field_simp [hzsub]
    have h2 : (1 : ℂ) - z = (1 : ℂ) / ρ.val := by
      apply (eq_div_iff hρ0).2
      simpa [mul_comm] using h1
    have hz_eq : z = 1 - 1 / (ρ.val : ℂ) := by
      calc
        z = 1 - ((1 : ℂ) - z) := by ring
        _ = 1 - 1 / (ρ.val : ℂ) := by simp [h2]
    exact hzavoid ρ hz_eq
  · -- `1/(1-z) = 1-ρ` gives the forbidden point for the paired zero.
    have hρ0 : ((pairedZero ρ).val : ℂ) ≠ 0 := NontrivialZero.ne_zero (pairedZero ρ)
    have h1 : ((pairedZero ρ).val : ℂ) * ((1 : ℂ) - z) = 1 := by
      have : ((pairedZero ρ).val : ℂ) = (1 : ℂ) / ((1 : ℂ) - z) := by
        simpa [s] using hs.symm
      calc
        ((pairedZero ρ).val : ℂ) * ((1 : ℂ) - z) =
            ((1 : ℂ) / ((1 : ℂ) - z)) * ((1 : ℂ) - z) := by
              rw [this]
        _ = 1 := by
          field_simp [hzsub]
    have h2 : (1 : ℂ) - z = (1 : ℂ) / (pairedZero ρ).val := by
      apply (eq_div_iff hρ0).2
      simpa [mul_comm] using h1
    have hz_eq : z = 1 - 1 / ((pairedZero ρ).val : ℂ) := by
      calc
        z = 1 - ((1 : ℂ) - z) := by ring
        _ = 1 - 1 / ((pairedZero ρ).val : ℂ) := by simp [h2]
    exact hzavoid (pairedZero ρ) hz_eq
end LiCriterion
