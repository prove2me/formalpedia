-- Prove2me | solution 1 for GroundTheory.PAdicHodge.nonempty_absoluteGaloisGroup_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:56.375176+00:00
-- url     : https://prove2.me/submissions/99c72b7a-67f9-49da-bd34-d63b0e3c1050

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Theorems.hex_15.hex_a0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_charZero_or_charP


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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
namespace GroundTheory.PAdicHodge
theorem _root_.solution :
    Nonempty (Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K♭) := by
  rcases IsPerfectoidField.charZero_or_charP (K := K) p with h0 | hp
  · exact ⟨absoluteGaloisGroupTiltEquiv K p⟩
  · exact ⟨absoluteGaloisGroupTiltEquivOfCharP K p⟩
end GroundTheory.PAdicHodge
