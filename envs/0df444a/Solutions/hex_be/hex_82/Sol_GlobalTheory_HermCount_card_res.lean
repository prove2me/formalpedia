-- Prove2me | solution 1 for GlobalTheory.HermCount.card_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:37.227726+00:00
-- url     : https://prove2.me/submissions/dd39b4af-f2e7-4a42-bf5f-80241ca40ffe

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
open GlobalTheory GlobalTheory.HermCount
namespace GlobalTheory.HermCount
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t : ℕ) :
    Nat.card (Res F t) = Spherical.qF F ^ t := by
  have hq := cardQuot_pow_of_prime (P := IsLocalRing.maximalIdeal 𝒪[F])
    (IsDiscreteValuationRing.not_a_field _) (i := t)
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, maximalIdeal_pow_eq] at hq
  rw [Res, hq]
  rfl
end GlobalTheory.HermCount
