-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:18:16.074674+00:00
-- url     : https://prove2.me/submissions/1bd3251d-1c95-4ff6-a169-dfb580ab02af

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Theorems.hex_d4.hex_e5.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution [StarRing E] {x : E} (hx : IntE x) : IntE (star x) := by
  rw [intE_iff] at hx ⊢
  exact hx.map (starRingEnd E).toIntAlgHom
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
