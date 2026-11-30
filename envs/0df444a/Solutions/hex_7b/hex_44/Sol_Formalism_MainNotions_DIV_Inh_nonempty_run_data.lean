-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_run_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:31.416119+00:00
-- url     : https://prove2.me/submissions/64445c65-18dd-4e1e-b708-c4853cd9f87d

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal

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
theorem _root_.solution (D : D7) (B : WeightFamilies.Prov D) (j : ℕ) : Nonempty (LiftErrorLocal.Run D B j) :=
  ⟨trivialRun D B j ⟨fun _ _ => 0, fun _ _ => 0, fun _ => antitone_const, fun _ => antitone_const, 0, ⟨0, rfl⟩⟩⟩
end Formalism.MainNotions.DIV.Inh
