-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.phiEx_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:38:41.789637+00:00
-- url     : https://prove2.me/submissions/956b58df-6245-4df7-b348-e978928c4b29

import Mathlib
import Definitions.hex_ac.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiExact
import Definitions.hex_c4.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiAsm
import Theorems.hex_9d.hex_ac.Thm_UpperTheory_Gal_TranscendenceTraces_map_res
import Theorems.hex_d5.hex_32.Thm_UpperTheory_Gal_TranscendenceTraces_phiE_app
import Theorems.hex_01.hex_26.Thm_UpperTheory_Gal_TranscendenceTraces_phiSec_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution (hU : PhiUniv) (hE : PhiExact) : PhiEx := by
  intro Q Z S p _
  refine ⟨phi p (ZMod Q), inferInstance, fun G => phiE p G, ⟨fun f A a => ?_, fun G J t => hU Q p G J t⟩,
    fun T hT => hE _ p T hT⟩
  rw [phiE_app, phiE_app, phiSec_map, DS.map_inc, map_res]
end UpperTheory.Gal.TranscendenceTraces
