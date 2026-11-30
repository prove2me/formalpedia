-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.aPlusQ_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:06:40.917139+00:00
-- url     : https://prove2.me/submissions/847744ba-465a-4c93-86d1-1b97a18bbd74

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Theorems.hex_a3.hex_3c.Thm_Formalism_MainNotions_DIV_Inh_sigPar_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (j : ℕ) (τ : D.what₂.Tau) (i : ℕ) (hi : i + 1 < D.R.k - 1 + D.R.m) :
    DV.aPlusQ D j τ (i + 1) ≤ DV.aPlusQ D j τ i := by
  have h := sigPar_step D τ i hi
  unfold DV.aPlusQ
  push_cast
  linarith
end Formalism.MainNotions.DIV.Inh
