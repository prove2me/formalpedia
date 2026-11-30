-- Prove2me | solution 1 for GlobalTheory.IdemCompare.val_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:18.650613+00:00
-- url     : https://prove2.me/submissions/068c00b7-6cd3-4baa-939b-0c050dc10ea9

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_2d.hex_f4.Thm_GlobalTheory_IdemCompare_integer_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution (O : ValuationSubring C) (τ : E →+* C) (I : Ideal (𝓞 E)) (u : O.ValueGroup)
    (h : ∀ x ∈ I, O.valuation (τ (x : E)) * u ≤ 1) (n : ℕ) :
    ∀ z ∈ I ^ n, O.valuation (τ (z : E)) * u ^ n ≤ 1 := by
  induction n with
  | zero =>
    intro z _
    rw [pow_zero, mul_one]
    exact (O.valuation_le_one_iff _).2 (integer_mem O τ z.isIntegral_coe)
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have := mul_le_one' (ih x hx) (h y hy)
      simp only [map_mul]
      calc _ = O.valuation (τ (x : E)) * u ^ n * (O.valuation (τ (y : E)) * u) := by
            rw [pow_succ]; ac_rfl
        _ ≤ 1 := this
    · simp only [map_add]
      rcases le_max_iff.1 (O.valuation.map_add (τ (x : E)) (τ (y : E))) with h1 | h1
      · exact (mul_le_mul_left h1 _).trans hx
      · exact (mul_le_mul_left h1 _).trans hy
end GlobalTheory.IdemCompare
