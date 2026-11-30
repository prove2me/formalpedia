-- Prove2me | solution 1 for GlobalTheory.PiolaAlg.derivation_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:09.094628+00:00
-- url     : https://prove2.me/submissions/2c10b8b5-4acc-4916-9273-e24fe0ee2d2a

import Mathlib
import Definitions.hex_ce.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
import Theorems.hex_a5.hex_b5.Thm_GlobalTheory_PiolaAlg_derivation_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PiolaAlg
open Finset Matrix
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
namespace GlobalTheory.PiolaAlg
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation K R R)
    (A : Matrix ι ι R) :
    D A.det = ∑ k, (A.updateRow k fun l => D (A k l)).det := by
  simp only [det_apply, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
  · simp only [h, one_smul, Units.neg_smul, map_neg, sum_neg_distrib, neg_inj]
    rw [derivation_prod]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun k _ => prod_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp [updateRow_apply]
    · rw [Function.update_of_ne hik, updateRow_apply, if_neg (σ.injective.ne hik)]
end GlobalTheory.PiolaAlg
