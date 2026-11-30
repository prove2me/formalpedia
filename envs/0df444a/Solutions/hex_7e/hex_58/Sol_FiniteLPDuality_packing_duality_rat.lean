-- Prove2me | solution 1 for FiniteLPDuality.packing_duality_rat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:01:02.139026+00:00
-- url     : https://prove2.me/submissions/bbc7d37e-28a7-4095-be0f-fa9ebd615cb2

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_70.hex_10.Thm_FiniteLP_Rat_exists_equal_primal_dual


set_option autoImplicit true
@[expose] public section
public section
open FiniteLPDuality
namespace FiniteLPDuality
theorem _root_.solution {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (A : I → E → ℚ) (g : I → ℚ) (hA : ∀ i e, 0 ≤ A i e) (hcover : ∀ i, ∃ e, 1 ≤ A i e) :
    ∃ (w : I → ℚ) (p : E → ℚ), (∀ i, 0 ≤ w i) ∧ (∀ e, ∑ i, A i e * w i ≤ 1) ∧
      (∀ e, 0 ≤ p e) ∧ (∀ i, g i ≤ ∑ e, A i e * p e) ∧ ∑ i, g i * w i = ∑ e, p e := by
  obtain ⟨pr, du, h⟩ := FiniteLP.Rat.exists_equal_primal_dual A g hA hcover
  exact ⟨pr.weight, du.price, pr.weight_nonneg, pr.capacity, du.price_nonneg, du.demand, h⟩
end FiniteLPDuality
