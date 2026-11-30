-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.card_RR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:19.080606+00:00
-- url     : https://prove2.me/submissions/842b39a6-24a2-41cd-a144-a7ab380154d1

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (D : D7) : Fintype.card D.div.RR.ι = D.what₂.Drows := by
  rw [← Module.finrank_eq_card_basis D.div.RR.b, D.RRV_finrank]
end Formalism.L2.GlobalTheoryTheory.FamRec
