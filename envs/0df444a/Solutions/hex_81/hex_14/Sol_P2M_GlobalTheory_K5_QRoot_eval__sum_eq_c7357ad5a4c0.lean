-- Prove2me | solution 1 for P2M_GlobalTheory_K5_QRoot_eval__sum_eq_c7357ad5a4c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:55:45.921815+00:00
-- url     : https://prove2.me/submissions/c43eb7bb-fae5-4626-a85b-9d28e6cc2997

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_0c.hex_88.Thm_GlobalTheory_K5_QRoot_qO_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (c : ℕ → O0 p) (k : ℕ) (y : ℕ → Lau p)
    (hy : ∀ j, AdicCompletion.evalₐ (pI p) k (c j) = Ideal.Quotient.mk _ (y j)) :
    AdicCompletion.evalₐ (pI p) k (∑ j ∈ Finset.range (p ^ n), vO p n (c j) * qO p ^ j) =
      Ideal.Quotient.mk _ (∑ j ∈ Finset.range (p ^ n), vL p n (y j) * HahnSeries.single (j : ℤ) (1 : ℤ_[p])) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, evalₐ_vO p n k _ _ (hy j), qO_pow, evalₐ_alg]
end GlobalTheory.K5.QRoot
