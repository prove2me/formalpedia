-- Prove2me | solution 1 for ColomboGeneralK2.Odd.volterraIntegrand_nonnegative_of_paired
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:57.166657+00:00
-- url     : https://prove2.me/submissions/115b9a9d-d698-4f00-8190-e62ed071516a

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_e5.hex_51.Thm_ColomboGeneralK2_Odd_leftStepDet_nonnegative
import Theorems.hex_13.hex_bf.Thm_ColomboGeneralK2_Odd_leftStepDet_support
import Theorems.hex_60.hex_d3.Thm_ColomboGeneralK2_Odd_rightStepDet_nonnegative
import Theorems.hex_e2.hex_95.Thm_ColomboGeneralK2_Odd_rightStepDet_support

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m q : Nat}
    {x : Fin (2 * m) → Real} {s u a b : Fin m → Real}
    (hSplit : PairedSplitNonnegative q x)
    (hs : StrictMono s) (hu : StrictMono u) (hsu : Paired s u)
    (ha : StrictMono a) (hb : StrictMono b) :
    0 ≤ volterraIntegrand q x s u (a, b) := by
  by_cases hleft : leftStepDet a s = 0
  · rw [volterraIntegrand, hleft, mul_zero, zero_mul]
  by_cases hright : rightStepDet u b = 0
  · rw [volterraIntegrand, hright, mul_zero]
  have has : ∀ i, a i < s i := leftStepDet_support ha hs hleft
  have hub : ∀ i, u i < b i := rightStepDet_support hu hb hright
  have hab : Paired a b := by
    intro i
    exact (has i).trans ((hsu i).trans (hub i))
  have hdet : 0 ≤ splitDet q x a b := hSplit a b ha hb hab
  have hleft_nonneg : 0 ≤ leftStepDet a s := leftStepDet_nonnegative ha hs
  have hright_nonneg : 0 ≤ rightStepDet u b := rightStepDet_nonnegative hu hb
  exact mul_nonneg (mul_nonneg hdet hleft_nonneg) hright_nonneg
end ColomboGeneralK2.Odd
