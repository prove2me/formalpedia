-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.allOf_instW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:40.415791+00:00
-- url     : https://prove2.me/submissions/5d3cfe5f-0c4a-47e8-a4eb-de7b26fd999a

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_f7.hex_47.Thm_Formalism_MainNotions_Inhab_allOf_eq
import Theorems.hex_96.hex_dc.Thm_Formalism_MainNotions_Inhab_bsA_val_eq
import Theorems.hex_45.hex_f4.Thm_Formalism_MainNotions_Inhab_extension_by_zero_val_eq
import Theorems.hex_85.hex_e8.Thm_Formalism_MainNotions_Inhab_offW_false_eq
import Theorems.hex_49.hex_9d.Thm_Formalism_MainNotions_Inhab_offW_true_eq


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
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (kapI : KapI) (ep : ℕ → ℕ)
    (hR : D.R = D'.R) (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val)
    (hT2 : D.host.T2 = D'.host.T2) (hu0 : D.host.u0.val = D'.host.u0.val)
    (hcls : D.host.cls = D'.host.cls)
    (hhP : ∀ p, (G.hP D p).val = (G.hP D' p).val)
    (hsc : L.sc = L'.sc) (hSc : L.Sc = L'.Sc) (heta : L.etaSz = L'.etaSz)
    (haT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.aT t = L'.aT t')
    (hbT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.bT t = L'.bT t')
    (hwj : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ c (t : G.HH D) (t' : G.HH D'), t.val = t'.val →
      wj D j (tauOf D (c, t)) = wj D' j (tauOf D' (c, t'))) :
    allOf (instW L kapI ep) = allOf (instW L' kapI ep) := by
  refine allOf_eq _ _ hR hTT hT2 hu0 hcls hhP hsc hSc heta ?_ ?_ rfl rfl haT hbT
  · intro h t h' t' hh ht
    exact bsA_val_eq (congrArg Ranks.toFrame hR) h t h' t' hh ht
  · intro j c t t' ht
    cases c
    · refine offW_false_eq L L' hR hTT hsc j t t' ht (fun h1 h2 => ?_)
      rw [hwj j h1 h2 false t t' ht]
      have e : G.bL L t = G.bL L' t' := extension_by_zero_val_eq (congrArg Ranks.toFrame hR) hTT _ _ hbT t t' ht
      rw [e]
    · exact offW_true_eq L L' hR hTT hT2 hu0 hsc j t t' ht (fun h1 h2 => hwj j h1 h2 true t t' ht)
end Formalism.MainNotions.Inhab
