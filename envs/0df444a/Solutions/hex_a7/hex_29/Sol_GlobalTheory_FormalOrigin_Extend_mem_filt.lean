-- Prove2me | solution 1 for GlobalTheory.FormalOrigin.Extend.mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:14.453549+00:00
-- url     : https://prove2.me/submissions/160e1aaf-1dbf-4c5f-8830-619d4c10d4c2

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesOfDerivationsKill
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
namespace GlobalTheory.FormalOrigin.Extend
theorem _root_.solution {σ R : Type} [CommRing R] (I : Ideal R) (k : ℕ) (F : MvPowerSeries σ R) :
    F ∈ filt I k ↔ ∀ α, MvPowerSeries.coeff α F ∈ I ^ (k - α.degree) := Iff.rfl
end GlobalTheory.FormalOrigin.Extend
