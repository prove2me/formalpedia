-- Prove2me | solution 1 for GlobalTheory.DensityOneTriv.absNorm_rpow_neg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:06:21.024493+00:00
-- url     : https://prove2.me/submissions/d1d1f3a2-0786-4059-8b60-f11470ea2658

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
theorem _root_.solution (s : ℝ) (P : HeightOneSpectrum (𝓞 L)) : 0 < xP s P := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm P
  unfold xP
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < Ideal.absNorm P.asIdeal)) _
end GlobalTheory.DensityOneTriv
