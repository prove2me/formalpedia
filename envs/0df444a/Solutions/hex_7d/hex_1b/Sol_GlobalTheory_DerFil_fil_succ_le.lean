-- Prove2me | solution 1 for GlobalTheory.DerFil.fil_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:36:33.743131+00:00
-- url     : https://prove2.me/submissions/473df57d-4703-4bbd-833f-3ab0f8b4af60

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.DerFil
namespace GlobalTheory.DerFil
theorem _root_.solution {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) (N : ℕ) :
    fil δ (N + 1) ≤ fil δ N :=
  Ideal.span_mono fun _ ⟨l, h1, h2, h3⟩ ↦ ⟨l, h1, by omega, h3⟩
end GlobalTheory.DerFil
