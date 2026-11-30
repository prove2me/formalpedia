-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.isSepClosure_padicAlgCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:49:45.230694+00:00
-- url     : https://prove2.me/submissions/b1cb2f29-64da-43cf-8302-f22a1d278639

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
omit [FiniteDimensional ℚ_[p] L]
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution : IsSepClosure L (PadicAlgCl p) :=
  ⟨inferInstance, inferInstance⟩
end GroundTheory.PAdicHodge.EigenWitt
