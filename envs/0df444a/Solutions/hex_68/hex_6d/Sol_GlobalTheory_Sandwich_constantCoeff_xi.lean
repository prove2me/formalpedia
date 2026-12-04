-- Prove2me | solution 1 for GlobalTheory.Sandwich.constantCoeff_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:20.908938+00:00
-- url     : https://prove2.me/submissions/e4461ceb-0287-4109-9488-90942384bb23

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePow
import Theorems.hex_7e.hex_91.Thm_GlobalTheory_Sandwich_charP_sub_one_pow_pred_eq_geom_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector Polynomial
open GlobalTheory GlobalTheory.Sandwich
namespace GlobalTheory.Sandwich
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p),
    WittVector.constantCoeff (GlobalTheory.Sandwich.xi ε) = (GlobalTheory.Sandwich.root ε - 1) ^ (p - 1) := by
  intro p _ O _ _ _ ε
  rw [charP_sub_one_pow_pred_eq_geom_sum, xi, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
end GlobalTheory.Sandwich
