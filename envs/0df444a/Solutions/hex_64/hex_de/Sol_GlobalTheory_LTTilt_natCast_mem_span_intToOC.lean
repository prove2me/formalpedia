-- Prove2me | solution 1 for GlobalTheory.LTTilt.natCast_mem_span_intToOC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:22:13.21736+00:00
-- url     : https://prove2.me/submissions/0784c2a7-fc8d-4338-8a6f-3ecfe6b4f5e1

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB
open GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) :
    ((l : ℕ) : OC l) ∈ span {intToOC K π} := by
  have := map_dvd (intToOC K) (GlobalTheory.AinfK.dvd_of_not_isUnit hπ (l_mem_max K))
  rw [map_natCast] at this
  exact Ideal.mem_span_singleton.2 this
end GlobalTheory.LTTilt
