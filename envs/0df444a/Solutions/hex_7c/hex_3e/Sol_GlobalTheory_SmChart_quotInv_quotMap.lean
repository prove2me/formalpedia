-- Prove2me | solution 1 for GlobalTheory.SmChart.quotInv_quotMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:43.64329+00:00
-- url     : https://prove2.me/submissions/eb3f6d08-5bb0-49d6-85a6-42041c3e3436

import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsStrictlySemistableIff
import Definitions.hex_c4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmooth
import Theorems.hex_1c.hex_d5.Thm_GlobalTheory_SmChart_subst_succ
import Theorems.hex_b8.hex_ac.Thm_GlobalTheory_SmChart_quotMap_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SmChart.subst_succ

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.SmChart
open MvPolynomial
namespace GlobalTheory.SmChart
theorem _root_.solution {O : Type} [CommRing O] (ϖ : O) (n : ℕ) :
    (quotInv ϖ n).comp (quotMap ϖ n) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [quotInv, quotMap_mk]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, quotMap_mk, aeval_X, subst_zero, RingHom.id_apply]
      simp only [quotInv, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
      rw [Ideal.Quotient.eq]
      rw [← neg_sub]; exact neg_mem (Ideal.subset_span rfl)
    · simp [quotInv, quotMap_mk]
end GlobalTheory.SmChart
