-- Prove2me | solution 1 for GlobalTheory.TwLangAb.iterate_eq_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:32:59.230852+00:00
-- url     : https://prove2.me/submissions/bb88135a-6158-4112-86c9-0a7e2ee3d9d8

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwLangAb
namespace GlobalTheory.TwLangAb
theorem _root_.solution {M : Type*} [CommGroup M] (τ : M →* M) (t : M) (i : ℕ) :
    (⇑τ)^[i] t = t * ∏ j ∈ Finset.range i, (⇑τ)^[j] (t⁻¹ * τ t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc (⇑τ)^[i + 1] t = (⇑τ)^[i] (τ t) := Function.iterate_succ_apply _ _ _
      _ = (⇑τ)^[i] (t * (t⁻¹ * τ t)) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [iterate_map_mul, ih, Finset.prod_range_succ, mul_assoc]
end GlobalTheory.TwLangAb
