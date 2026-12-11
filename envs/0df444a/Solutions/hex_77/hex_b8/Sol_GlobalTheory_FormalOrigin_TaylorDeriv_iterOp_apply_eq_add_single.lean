-- Prove2me | solution 1 for GlobalTheory.FormalOrigin.TaylorDeriv.iterOp_apply_eq_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:56.162516+00:00
-- url     : https://prove2.me/submissions/41c6bfe1-dc49-4c20-93b3-29c621d940c8

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesDerivationEqPderiv
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_FormalOrigin_TaylorDeriv_foldr_iterate_comm
import Theorems.hex_3b.hex_15.Thm_GlobalTheory_FormalOrigin_TaylorDeriv_foldr_iterate_add_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.TaylorDeriv
namespace GlobalTheory.FormalOrigin.TaylorDeriv
theorem _root_.solution {A : Type} {n : ℕ} (ds : Fin n → A → A)
    (h : ∀ a b f, ds a (ds b f) = ds b (ds a f)) (α : Fin n →₀ ℕ) (a : Fin n) (f : A) :
    iterOp ds α (ds a f) = iterOp ds (α + Finsupp.single a 1) f := by
  unfold iterOp
  rw [foldr_iterate_comm ds h, foldr_iterate_add_single ds h α a f _ (List.nodup_finRange n) (List.mem_finRange a)]
end GlobalTheory.FormalOrigin.TaylorDeriv
