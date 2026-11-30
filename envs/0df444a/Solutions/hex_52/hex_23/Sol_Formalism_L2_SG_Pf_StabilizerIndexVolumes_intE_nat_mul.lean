-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:38.638732+00:00
-- url     : https://prove2.me/submissions/003b30d7-5c71-4a18-96ae-a538b3fc2cfd

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Theorems.hex_47.hex_22.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_nat
import Theorems.hex_f4.hex_e3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_mul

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
theorem _root_.solution (k : ℕ) {x : E} (hx : IntE x) : IntE ((k : E) * x) := intE_mul (intE_nat k) hx
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
