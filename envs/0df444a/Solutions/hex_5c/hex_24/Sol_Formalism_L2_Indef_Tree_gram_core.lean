-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.gram_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:40:22.172904+00:00
-- url     : https://prove2.me/submissions/f32c81dd-e012-4d33-9124-242b35e4a30d

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_be.hex_d0.Thm_Formalism_L2_Indef_Tree_dot_conj
import Theorems.hex_85.hex_4c.Thm_Formalism_L2_Indef_Tree_re_dot_self_nonneg
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


section
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
namespace Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace FunData
variable {Bs : DefBase K} {Df : DefSide Bs} (O : FunData K Df)
end FunData
section Leaves
variable {Bs : DefBase K} {Df : DefSide Bs}
end Leaves
section Sizes
variable {Bs : DefBase K} {Df : DefSide Bs}
end Sizes
section Hence
open PI.LocGlobInclWork
end Hence
section IPFirst
private theorem star_sum_dotProduct_sum {ι P : Type} [Fintype ι] [Fintype P] (x y : P → ι → ℂ) :
    star (∑ p, x p) ⬝ᵥ ∑ p, y p = ∑ p, ∑ p', star (x p) ⬝ᵥ y p' := by
  simp only [dotProduct, Finset.sum_apply, Pi.star_apply, star_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
private theorem star_ofReal_smul_dotProduct_ofReal_smul {ι : Type} [Fintype ι] (x y : ℝ) (u w : ι → ℂ) :
    star ((x : ℂ) • u) ⬝ᵥ ((y : ℂ) • w) = ((x * y : ℝ) : ℂ) * (star u ⬝ᵥ w) := by
  have hx : star (x : ℂ) = x := Complex.conj_ofReal x
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring
variable {Bs : DefBase K} {Df : DefSide Bs}
end IPFirst
section Main
variable {Bs : DefBase K} {Df : DefSide Bs}
end Main
end Formalism.L2.Indef.Tree
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.Indef.Tree
theorem _root_.solution {ι₁ ι₂ P : Type} [Fintype ι₁] [Fintype ι₂] [Fintype P] (a : P → ι₁ → ℂ) (A : P → ι₂ → ℂ)
    (s : P → ℝ) (m : ℝ)
    (hA : ∀ p p', star (A p) ⬝ᵥ A p' = (s p : ℂ) * (star (a p) ⬝ᵥ a p'))
    (hm : ∀ p, a p ≠ 0 → m ≤ s p) :
    m * (star (∑ p, a p) ⬝ᵥ ∑ p, a p).re ≤ (star (∑ p, A p) ⬝ᵥ ∑ p, A p).re := by
  set c : P → ℝ := fun p => Real.sqrt (max (s p - m) 0) with hc
  have key : ∀ p p', (s p : ℂ) * (star (a p) ⬝ᵥ a p') =
      ((m : ℂ) + ((c p * c p' : ℝ) : ℂ)) * (star (a p) ⬝ᵥ a p') := by
    intro p p'
    by_cases h0 : star (a p) ⬝ᵥ a p' = 0
    · rw [h0, mul_zero, mul_zero]
    · have hp : a p ≠ 0 := by
        intro h
        apply h0
        simp [h]
      have hs : s p = s p' := by
        have e1 := hA p' p
        have e2 := congrArg star (hA p p')
        rw [dot_conj, star_mul', dot_conj] at e2
        rw [e2] at e1
        have h0' : star (a p') ⬝ᵥ a p ≠ 0 := by
          rw [← dot_conj]
          exact star_ne_zero.mpr h0
        have e3 := mul_right_cancel₀ h0' e1
        have e4 : star ((s p : ℝ) : ℂ) = ((s p : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [e4] at e3
        exact_mod_cast e3
      have hm1 : m ≤ s p := hm p hp
      have hcc : c p * c p' = s p - m := by
        simp only [hc]
        rw [← hs, Real.mul_self_sqrt (le_max_right _ _), max_eq_left (by linarith)]
      rw [hcc]
      push_cast
      ring
  have hL : star (∑ p, A p) ⬝ᵥ ∑ p, A p = ∑ p, ∑ p', (s p : ℂ) * (star (a p) ⬝ᵥ a p') := by
    rw [star_sum_dotProduct_sum]
    simp only [hA]
  have hR : ∑ p, ∑ p', (s p : ℂ) * (star (a p) ⬝ᵥ a p') =
      (m : ℂ) * (star (∑ p, a p) ⬝ᵥ ∑ p, a p) +
        star (∑ p, ((c p : ℝ) : ℂ) • a p) ⬝ᵥ ∑ p, ((c p : ℝ) : ℂ) • a p := by
    rw [star_sum_dotProduct_sum a a, star_sum_dotProduct_sum (fun p => ((c p : ℝ) : ℂ) • a p) (fun p => ((c p : ℝ) : ℂ) • a p)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    rw [key p p', star_ofReal_smul_dotProduct_ofReal_smul]
    push_cast
    ring
  rw [hL, hR, Complex.add_re, Complex.re_ofReal_mul]
  linarith [re_dot_self_nonneg (∑ p, ((c p : ℝ) : ℂ) • a p)]
end Formalism.L2.Indef.Tree
