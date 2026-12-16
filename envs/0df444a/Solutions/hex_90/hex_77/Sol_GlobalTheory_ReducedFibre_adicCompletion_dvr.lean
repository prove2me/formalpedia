-- Prove2me | solution 1 for GlobalTheory.ReducedFibre.adicCompletion_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:17:30.629778+00:00
-- url     : https://prove2.me/submissions/2a8c9611-dc90-46f3-a4cd-871cdd000db7

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowNotMemMaximalIdealPowSucc
import Theorems.hex_9e.hex_d3.Thm_GlobalTheory_ReducedFibre_pow_notMem_maximalIdeal_pow_succ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1b.hex_72.Thm_GlobalTheory_NormIntegers_isAdicComplete_of_fg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.ReducedFibre
namespace GlobalTheory.ReducedFibre
theorem _root_.solution {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : π ∈ nonZeroDivisors R)
    (fg : (maximalIdeal R).FG) :
    haveI := AdicCompletion.isLocalRing_of_fg fg
    ∃ _ : IsDomain (AdicCompletion (maximalIdeal R) R),
      IsDiscreteValuationRing (AdicCompletion (maximalIdeal R) R) ∧
      Irreducible (algebraMap R (AdicCompletion (maximalIdeal R) R) π) := by
  haveI := AdicCompletion.isLocalRing_of_fg fg
  haveI := AdicCompletion.isAdicComplete_of_fg fg
  refine GlobalTheory.isDiscreteValuationRing_of_maximalIdeal_eq_span ?_ ?_
  · rw [AdicCompletion.maximalIdeal_eq_map_of_fg fg, hπ, Ideal.map_span, Set.image_singleton]
  · rintro ⟨k, hk⟩
    rw [← map_pow] at hk
    have h := congrArg (AdicCompletion.eval (maximalIdeal R) R (k + 1)) hk
    rw [show algebraMap R (AdicCompletion (maximalIdeal R) R) (π ^ k) =
      AdicCompletion.of (maximalIdeal R) R (π ^ k) from rfl, AdicCompletion.eval_of, map_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at h
    exact pow_notMem_maximalIdeal_pow_succ hπ hreg k h
end GlobalTheory.ReducedFibre
