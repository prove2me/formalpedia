-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.mem_SOf_plF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:50:12.066044+00:00
-- url     : https://prove2.me/submissions/82aca9ee-a23e-41e9-9ca8-aca854d852fa

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_54.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_plF
import Theorems.hex_d5.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (w : D.what₂.places.Pl) : plF D w ∈ SOf L ↔ D.what₂.places.resChar w ∈ prOf L := by
  rw [mem_SOf, prBelow_plF]
end Formalism.L2.GlobalTheoryTheory.FamRec
