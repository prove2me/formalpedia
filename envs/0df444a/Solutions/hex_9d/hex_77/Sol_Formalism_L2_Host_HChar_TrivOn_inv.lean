-- Prove2me | solution 1 for Formalism.L2.Host.HChar.TrivOn.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:04:57.784976+00:00
-- url     : https://prove2.me/submissions/0a4a08c3-5974-4994-bcd4-908c9209a109

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_f2.hex_15.Thm_Formalism_L2_Host_HChar_resFin_inv
import Theorems.hex_57.hex_d8.Thm_Formalism_L2_Host_HChar_resInf_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
open Formalism.L2.Host.HChar
namespace Formalism.L2.Host.HChar
namespace TrivOn
theorem _root_.solution {χ : HChar L} (h : χ.TrivOn F) : (χ⁻¹).TrivOn F :=
  ⟨fun v k => by rw [resFin_inv, h.1, inv_one], fun w k => by rw [resInf_inv, h.2, inv_one]⟩
end TrivOn
end Formalism.L2.Host.HChar
