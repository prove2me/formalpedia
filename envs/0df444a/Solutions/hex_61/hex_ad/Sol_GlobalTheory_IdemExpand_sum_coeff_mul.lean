-- Prove2me | solution 1 for GlobalTheory.IdemExpand.sum_coeff_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:23.201156+00:00
-- url     : https://prove2.me/submissions/4faeff30-8d36-4c76-b5eb-8a349ba95188

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_84.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.IdemExpand
namespace GlobalTheory.IdemExpand
theorem _root_.solution {G : Type} [Group G] [Fintype G] (x y : MonoidAlgebra ℂ G) (ψ : G → ℂ) :
    ∑ g, (x * y).coeff g * ψ g = ∑ b, y.coeff b * ∑ a, x.coeff a * ψ (a * b) := by
  have h : ∀ g, (x * y).coeff g = ∑ b, x.coeff (g * b⁻¹) * y.coeff b := by
    intro g
    rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
    intro i; simp
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight b⁻¹) _ _ fun g => ?_
  simp only [Equiv.coe_mulRight, inv_mul_cancel_right]
  ring
end GlobalTheory.IdemExpand
