-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.measurableSet_detNorm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:11.85821+00:00
-- url     : https://prove2.me/submissions/88eb3ff3-ae1d-4928-b2a7-23f36cf80cf2

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_OrbitTerm_measurable_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.OrbitTerm
theorem _root_.solution : MeasurableSet {g : MatInf E j | 0 < detNorm E j g} :=
  measurableSet_lt measurable_const measurable_detNorm
end GlobalTheory.OrbitTerm
