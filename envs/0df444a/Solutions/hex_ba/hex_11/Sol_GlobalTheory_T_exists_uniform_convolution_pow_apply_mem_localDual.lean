-- Prove2me | solution 1 for GlobalTheory.T.exists_uniform_convolution_pow_apply_mem_localDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:36.161192+00:00
-- url     : https://prove2.me/submissions/4d84c94f-ddd8-4db4-9c29-1f1ea84db9f8

import Mathlib
import Definitions.hex_ee.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformConvolutionPowApplyMemLocalDual
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_15.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformConvolutionPowApplyMemLocalDualStatement
import Theorems.hex_bf.hex_2f.Thm_GlobalTheory_LocalDualNil_exists_pow_apply_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (n : ℕ) (m : Ideal O), m.IsMaximal → IsLocalRing (G.dual.A n) → ∃ r : ℕ, ∀ φ : G.dual.A n, φ 1 ∈ m → ∀ s, r ≤ s → ∀ a : G.A n, (φ ^ s) a ∈ m := by
  first | exact @GlobalTheory.LocalDualNil.exists_pow_apply_mem | exact GlobalTheory.LocalDualNil.exists_pow_apply_mem | (intros; apply GlobalTheory.LocalDualNil.exists_pow_apply_mem <;> assumption)
end _root_.GlobalTheory.T
