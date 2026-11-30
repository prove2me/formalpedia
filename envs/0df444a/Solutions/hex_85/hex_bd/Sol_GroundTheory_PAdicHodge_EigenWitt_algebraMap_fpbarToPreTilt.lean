-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.algebraMap_fpbarToPreTilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:36:48.373381+00:00
-- url     : https://prove2.me/submissions/40d26bcb-c948-45f6-910b-8fa45396c608

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt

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
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution (a : Fpbar p) :
    algebraMap 𝒪♭ C♭ (fpbarToPreTilt a) = fpbarToTilt a :=
  congrArg Subtype.val ((preTiltRangeEquiv (p := p)).apply_symm_apply (fpbarToRange a))
end GroundTheory.PAdicHodge.EigenWitt
