-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_cusp_provision
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:42.818135+00:00
-- url     : https://prove2.me/submissions/906dccfa-cdc1-487d-ac9e-cdc7b6a4913b

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (h : OsRingOfIntegers D) : Nonempty (Formalism.MainNotions.WeightFamilies.Prov D) := by
  obtain ⟨K, hf, hn, ⟨e⟩⟩ := h
  exact ⟨zeroCuspModel D K e⟩
end Formalism.MainNotions.DIV.Inh
