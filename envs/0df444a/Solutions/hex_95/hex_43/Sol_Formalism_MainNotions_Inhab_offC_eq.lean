-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.offC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:20:40.153149+00:00
-- url     : https://prove2.me/submissions/785232ac-b675-4468-8ec5-63c72b2e2976

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_e2.hex_75.Thm_Formalism_MainNotions_Inhab_offC_false_eq
import Theorems.hex_00.hex_ac.Thm_Formalism_MainNotions_Inhab_thick_iff_val
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} (hR : D.R = D'.R)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (hT2 : D.host.T2 = D'.host.T2)
    (hu0 : D.host.u0.val = D'.host.u0.val) (sc : Scale) (j : ℕ) (c : Bool) (t : G.HH D) (t' : G.HH D')
    (ht : t.val = t'.val) : offC D sc j (c, t) = offC D' sc j (c, t') := by
  cases c
  · exact offC_false_eq hR hTT sc j t t' ht
  · have h1 := thick_iff_val (congrArg Ranks.toFrame hR) hT2 hu0 t t' ht
    have h2 : ¬ G.IsTopPl D (true, t) := fun h => Bool.noConfusion h.1
    have h3 : ¬ G.IsTopPl D' (true, t') := fun h => Bool.noConfusion h.1
    unfold offC
    rw [if_neg h2, if_neg h3, hR]
    by_cases h : G.IsThickPl D (true, t)
    · rw [if_pos h, if_pos (h1.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (h1.2 h'))]
end Formalism.MainNotions.Inhab
