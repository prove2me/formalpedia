-- Prove2me | solution 1 for GlobalTheory.Nef.LineBound.le_ordVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:59:10.272115+00:00
-- url     : https://prove2.me/submissions/4c6584d8-e88b-427a-a8f4-46be6b4a9103

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_a8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAtOfNe
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Polynomial
set_option autoImplicit false
open GlobalTheory GlobalTheory.Nef GlobalTheory.Nef.LineBound
namespace GlobalTheory.Nef.LineBound
theorem _root_.solution {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} (v : Place k F) (x : Fin n → F)
    (hx : x ≠ 0) (m : ℤ) (h : ∀ i, v.1 (x i) ≤ WithZero.exp (-m)) : m ≤ ordVec v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h0 : v.1 (x i) ≠ 0 := (Valuation.ne_zero_iff _).2 hi
  have h1 : v.1 (x i) ≤ nrm v x := Finset.le_sup (f := fun j => v.1 (x j)) (Finset.mem_univ i)
  have h2 : nrm v x ≠ 0 := fun h' => h0 (le_antisymm (h' ▸ h1) zero_le)
  have h3 : nrm v x ≤ WithZero.exp (-m) := Finset.sup_le fun j _ => h j
  have h4 := (WithZero.log_le_log h2 WithZero.exp_ne_zero).2 h3
  rw [WithZero.log_exp] at h4
  unfold ordVec
  omega
end GlobalTheory.Nef.LineBound
