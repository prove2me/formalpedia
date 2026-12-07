-- Prove2me | solution 1 for GlobalTheory.LTTilt.isTiltOf_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:16.593511+00:00
-- url     : https://prove2.me/submissions/24dbc33b-f8ab-469d-9413-a16c12aa0de3

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))] {f : ℕ} {π : O}
namespace GlobalTheory.LTTilt
theorem _root_.solution {x : PreTilt O l} {v : ℕ → O} (hx : IsTiltOf f π x v) :
    IsTiltOf f π (-x) (fun n => -v n) := by
  intro n
  obtain ⟨a, ha, ha'⟩ := hx n
  refine ⟨-a, by rw [map_neg, ha, map_neg], ?_⟩
  have := (span {π}).neg_mem ha'
  convert this using 1
  ring
end GlobalTheory.LTTilt
