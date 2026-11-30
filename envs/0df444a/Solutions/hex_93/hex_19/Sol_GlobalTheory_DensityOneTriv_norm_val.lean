-- Prove2me | solution 1 for GlobalTheory.DensityOneTriv.norm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:39:36.794202+00:00
-- url     : https://prove2.me/submissions/68e65338-ce62-490a-9640-888e0a8644b3

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
noncomputable section
open GlobalTheory GlobalTheory.DensityOneTriv
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.DensityOneTriv
theorem _root_.solution {ψ : HChar L} (hu : ψ.IsUnitary) (P : HeightOneSpectrum (𝓞 L)) :
    ‖((ψ.val P : ℂˣ) : ℂ)‖ = 1 := hu _
end GlobalTheory.DensityOneTriv
