-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:47:43.956308+00:00
-- url     : https://prove2.me/submissions/1965205e-7c08-4661-9b71-1cb7a1044062

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Theorems.hex_52.hex_23.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_nat_mul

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
theorem _root_.solution {m : ℕ} (k : ℕ) {x : E} (h : IntE ((m : E) * x)) : IntE (((k * m : ℕ) : E) * x) := by
  have : ((k * m : ℕ) : E) * x = (k : E) * ((m : E) * x) := by push_cast; ring
  rw [this]; exact intE_nat_mul k h
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
