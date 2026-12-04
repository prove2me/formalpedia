-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isAlgClosed_iff_isAlgClosed_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:00:05.659459+00:00
-- url     : https://prove2.me/submissions/c692b51f-7751-478b-ab83-f8055b8dad2e

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Theorems.hex_18.hex_7f.Thm_GroundTheory_PAdicHodge_isAlgClosed_iff_isAlgClosed_tilt_of_isAlgClosed
import Theorems.hex_15.hex_a0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_charZero_or_charP
import Theorems.hex_43.hex_93.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_of_ringEquiv
import Theorems.hex_20.hex_7e.Thm_GroundTheory_PAdicHodge_isPerfectoidField_of_isAlgClosed_of_normedAlgebra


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
theorem _root_.solution : IsAlgClosed K ↔ IsAlgClosed K♭ := by
  rcases IsPerfectoidField.charZero_or_charP (K := K) p with h0 | hp
  · have := IsPerfectoidField.completeSpace (K := K) p
    have : IsPerfectoidField (CompletedAlgClosure K) p :=
      isPerfectoidField_of_isAlgClosed_of_normedAlgebra K (CompletedAlgClosure K) p
    exact isAlgClosed_iff_isAlgClosed_tilt_of_isAlgClosed (CompletedAlgClosure K)
  · exact ⟨fun _ => IsAlgClosed.of_ringEquiv K K♭ (tiltRingEquivOfCharP K p).symm,
      fun _ => IsAlgClosed.of_ringEquiv K♭ K (tiltRingEquivOfCharP K p)⟩
end GroundTheory.PAdicHodge
