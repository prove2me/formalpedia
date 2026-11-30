-- Prove2me | solution 1 for GlobalTheory.Square.sum_le_sum_add_card_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T22:33:00.492468+00:00
-- url     : https://prove2.me/submissions/0977e8bb-9475-4e14-873f-f3f51dc96c1c

import Mathlib
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompLeSumOfInjOn
import Theorems.hex_5b.hex_ba.Thm_GlobalTheory_Square_sum_comp_le_sum_of_injOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset GlobalTheory.Square
open Formalism.DivisionValues (vw conjPl)
open Formalism.PairingDivisionLocalBalance (Pl wt)
open GlobalTheory GlobalTheory.Square
namespace GlobalTheory.Square
theorem _root_.solution {ι : Type*} (T : Finset ι) (S : Finset ℤ) (f : ι → ℤ)
    (g : ℤ → ℝ) (u : ι → ℝ) (c : ℝ) (hf : Set.InjOn f T) (hS : ∀ t ∈ T, f t ∈ S)
    (hg : ∀ s ∈ S, 0 ≤ g s) (hu : ∀ t ∈ T, u t ≤ g (f t) + c) :
    ∑ t ∈ T, u t ≤ ∑ s ∈ S, g s + (T.card : ℝ) * c := by
  have h1 := Finset.sum_le_sum hu
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  have h2 := sum_comp_le_sum_of_injOn T S f g hf hS hg
  linarith
end GlobalTheory.Square
