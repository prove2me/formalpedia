-- Prove2me | solution 1 for LiCriterion.xiE1ShiftedProd_sq_eq_tprod_xiPairedFactor_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:05.881633+00:00
-- url     : https://prove2.me/submissions/87ebe252-6349-4712-b0e1-2e3d39262923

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
import Theorems.hex_b8.hex_bd.Thm_LiCriterion_eventually_le_norm_of_summable_inv_norm_sq
import Theorems.hex_0a.hex_f3.Thm_LiCriterion_norm_div_sub_half_le_half
import Theorems.hex_8b.hex_5f.Thm_LiCriterion_inv_norm_sub_half_sq_le
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_64.hex_28.Thm_Hadamard_weierstrass_E_one
import Theorems.hex_94.hex_21.Thm_Hadamard_weierstrass_E_small_disk_norm_sub_one_le
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma weierstrass_E_one_mul_neg (w : ℂ) :
    Hadamard.weierstrass_E 1 w *
        Hadamard.weierstrass_E 1 (-w) = 1 - w ^ 2 := by
  have hexp : Complex.exp w * Complex.exp (-w) = 1 := by
    calc
      Complex.exp w * Complex.exp (-w) = Complex.exp (w + (-w)) := by
        simpa using (Complex.exp_add w (-w)).symm
      _ = 1 := by simp
  calc
    Hadamard.weierstrass_E 1 w *
        Hadamard.weierstrass_E 1 (-w)
        = ((1 - w) * Complex.exp w) * ((1 - (-w)) * Complex.exp (-w)) := by
            simp [Hadamard.weierstrass_E_one]
    _ = ((1 - w) * (1 + w)) * (Complex.exp w * Complex.exp (-w)) := by
          ring
    _ = (1 - w ^ 2) * (Complex.exp w * Complex.exp (-w)) := by
          ring
    _ = (1 - w ^ 2) * 1 := by
          simp [hexp]
    _ = 1 - w ^ 2 := by simp
private lemma multipliable_xiE1ShiftedProd_term_of_genus_one (s : ℂ)
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2)) :
    Multipliable (fun ρ : NontrivialZero =>
      Hadamard.weierstrass_E 1 ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))) := by
  classical
  let f : NontrivialZero → ℂ := fun ρ =>
    Hadamard.weierstrass_E 1 ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))
  let g : NontrivialZero → ℂ := fun ρ => f ρ - 1
  let C : ℝ := 16 * ‖s - (1 / 2 : ℂ)‖ ^ 2
  have hsum_dom : Summable (fun ρ : NontrivialZero => C * ((1 : ℝ) / ‖ρ.val‖ ^ 2)) :=
    hgenus.const_smul C
  have hbound :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite, ‖g ρ‖ ≤ C * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
    -- Choose `‖ρ‖` large enough so that the shifted argument has norm ≤ 1 / 2.
    let R : ℝ := max 1 (4 * ‖s - (1 / 2 : ℂ)‖)
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlarge : ∀ᶠ ρ : NontrivialZero in Filter.cofinite, R ≤ ‖ρ.val‖ :=
      eventually_le_norm_of_summable_inv_norm_sq hgenus (R := R) hRpos
    filter_upwards [hlarge] with ρ hρR
    have hρ1 : (1 : ℝ) ≤ ‖ρ.val‖ := le_trans (le_max_left _ _) hρR
    have hρbig : (4 * ‖s - (1 / 2 : ℂ)‖ : ℝ) ≤ ‖ρ.val‖ := le_trans (le_max_right _ _) hρR
    let w : ℂ := (s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))
    have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) := by
      simpa [w] using norm_div_sub_half_le_half (s := s) (ρ := (ρ.val : ℂ)) hρ1 hρbig
    have hE :
        ‖Hadamard.weierstrass_E 1 w - 1‖ ≤ 4 * ‖w‖ ^ (1 + 1) := by
      simpa using
        (Hadamard.weierstrass_E_small_disk_norm_sub_one_le (h := 1) (z := w)
          hw_le)
    have hE' : ‖f ρ - 1‖ ≤ 4 * ‖w‖ ^ 2 := by
      simpa [f, w] using hE
    have hw_sq : ‖w‖ ^ 2 = ‖s - (1 / 2 : ℂ)‖ ^ 2 / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
      simp [w, div_pow]
    have hinv :
        (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 ≤ (4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) :=
      inv_norm_sub_half_sq_le (ρ := ρ) hρ1
    have hcalc : 4 * ‖w‖ ^ 2 ≤ C * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
      -- Multiply the denominator estimate by `4 * ‖s-1 / 2‖^2`.
      have hmul :=
        mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (4 : ℝ) * ‖s - (1 / 2 : ℂ)‖ ^ 2)
      -- Rewrite `‖w‖^2` and close by `simp`ping constants.
      -- `‖w‖^2 = ‖s-1 / 2‖^2 / ‖ρ-1 / 2‖^2` and `C = 16 * ‖s-1 / 2‖^2`.
      -- (Avoid `ring_nf`/`field_simp` here for performance.)
      have h44 : (4 : ℝ) * 4 = (16 : ℝ) := by norm_num
      simpa [hw_sq, div_eq_mul_inv, C, mul_assoc, mul_left_comm, mul_comm, h44] using hmul
    have hg : ‖g ρ‖ = ‖f ρ - 1‖ := by simp [g]
    have hmain : ‖f ρ - 1‖ ≤ C * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := le_trans hE' hcalc
    simpa [hg] using hmain
  have hsum : Summable (fun ρ : NontrivialZero => ‖g ρ‖) :=
    Summable.of_norm_bounded_eventually hsum_dom (by simpa [C] using hbound)
  have hmul : Multipliable (fun ρ : NontrivialZero => (1 : ℂ) + g ρ) :=
    _root_.multipliable_one_add_of_summable hsum
  simpa [g, f, add_sub_cancel] using hmul
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2)) (s : ℂ) :
    (xiE1ShiftedProd s) ^ 2 = ∏' ρ : NontrivialZero, xiPairedFactor ρ s := by
  classical
  let f : NontrivialZero → ℂ := fun ρ =>
    Hadamard.weierstrass_E 1 ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))
  let g : NontrivialZero → ℂ := fun ρ => f (pairedZero ρ)
  have hf : Multipliable f := multipliable_xiE1ShiftedProd_term_of_genus_one (s := s) hgenus
  have hg : Multipliable g := by
    -- Reindexing by the involution preserves multipliability.
    simpa [g, Function.comp_def, coe_pairedZeroEquiv] using
      (pairedZeroEquiv.multipliable_iff (f := f)).2 hf
  have htprod_g : (∏' ρ : NontrivialZero, g ρ) = ∏' ρ : NontrivialZero, f ρ := by
    simpa [g, coe_pairedZeroEquiv] using (pairedZeroEquiv.tprod_eq f)
  have hmul :
      (∏' ρ : NontrivialZero, f ρ * g ρ)
        =
      (∏' ρ : NontrivialZero, f ρ) * ∏' ρ : NontrivialZero, g ρ := by
    simpa using (hf.tprod_mul hg)
  have hterm : ∀ ρ : NontrivialZero, f ρ * g ρ = xiPairedFactor ρ s := by
    intro ρ
    have harg :
        (s - (1 / 2 : ℂ)) / ((pairedZero ρ).val - (1 / 2 : ℂ))
          =
        -((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) := by
      -- Avoid `simp` loops around `1 / 2` vs `2⁻¹`.
      rw [pairedZero_val]
      have hden1 :
          (1 : ℂ) - (ρ.val : ℂ) - (1 / 2 : ℂ) = (2⁻¹ : ℂ) - (ρ.val : ℂ) := by
        ring
      rw [hden1]
      have hden2 :
          (2⁻¹ : ℂ) - (ρ.val : ℂ) = -((ρ.val : ℂ) - (2⁻¹ : ℂ)) := by
        ring
      rw [hden2]
      simpa using (div_neg (a := s - (2⁻¹ : ℂ)) (b := (ρ.val : ℂ) - (2⁻¹ : ℂ)))
    -- Use `E₁(w)E₁(-w) = 1 - w^2`.
    dsimp [f, g]
    -- Rewrite the second argument into `-w` using `harg`.
    rw [harg]
    simpa [xiPairedFactor] using
      (weierstrass_E_one_mul_neg ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))))
  have hfg :
      (∏' ρ : NontrivialZero, f ρ * g ρ) = ∏' ρ : NontrivialZero, xiPairedFactor ρ s := by
    refine tprod_congr ?_
    intro ρ
    simp [hterm ρ]
  have : (∏' ρ : NontrivialZero, f ρ) ^ 2 = ∏' ρ : NontrivialZero, xiPairedFactor ρ s := by
    calc
      (∏' ρ : NontrivialZero, f ρ) ^ 2
          = (∏' ρ : NontrivialZero, f ρ) * ∏' ρ : NontrivialZero, f ρ := by
              simp [pow_two]
      _ = (∏' ρ : NontrivialZero, f ρ) * ∏' ρ : NontrivialZero, g ρ := by
            simp [htprod_g]
      _ = ∏' ρ : NontrivialZero, f ρ * g ρ := by
            simpa using hmul.symm
      _ = ∏' ρ : NontrivialZero, xiPairedFactor ρ s := hfg
  simpa [xiE1ShiftedProd, f] using this
end LiCriterion
