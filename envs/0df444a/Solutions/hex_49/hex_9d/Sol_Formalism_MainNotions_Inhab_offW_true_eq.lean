-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.offW_true_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:59.257301+00:00
-- url     : https://prove2.me/submissions/3049a55f-ebda-4ab2-96b0-b56074548975

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_95.hex_43.Thm_Formalism_MainNotions_Inhab_offC_eq
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (hR : D.R = D'.R)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (hT2 : D.host.T2 = D'.host.T2)
    (hu0 : D.host.u0.val = D'.host.u0.val) (hsc : L.sc = L'.sc) (j : ℕ)
    (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val)
    (hwj : 1 ≤ j → j ≤ D.R.m → wj D j (tauOf D (true, t)) = wj D' j (tauOf D' (true, t'))) :
    offW L j (true, t) = offW L' j (true, t') := by
  have hl : j ∈ SizeData₂.lifts D ↔ j ∈ SizeData₂.lifts D' := by unfold SizeData₂.lifts; rw [hR]
  unfold offW
  by_cases hj : j ∈ SizeData₂.lifts D
  · rw [if_pos hj, if_pos (hl.1 hj)]
    have hj' := Finset.mem_Icc.1 hj
    rw [if_neg (fun h => Bool.noConfusion h.1), if_neg (fun h => Bool.noConfusion h.1), hwj hj'.1 hj'.2]
  · rw [if_neg hj, if_neg (fun h' => hj (hl.2 h')), hsc]
    exact offC_eq hR hTT hT2 hu0 _ j true t t' ht
end Formalism.MainNotions.Inhab
