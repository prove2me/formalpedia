-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.dg_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:04:08.137702+00:00
-- url     : https://prove2.me/submissions/df191f3f-c63b-4d1c-a461-99ff9ea80856

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
namespace GlobalTheory.ThA.TorusElt
theorem _root_.solution (i : Fin (2 * r + k + 1)) (h1 : r ≤ i.val) (h2 : i.val ≤ r + k) : dg k r α i = 1 := by
  unfold dg
  rw [if_neg (Nat.not_lt.mpr h1), if_pos h2]
end GlobalTheory.ThA.TorusElt
