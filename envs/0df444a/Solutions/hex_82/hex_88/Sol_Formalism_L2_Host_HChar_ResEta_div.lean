-- Prove2me | solution 1 for Formalism.L2.Host.HChar.ResEta.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:05:16.643318+00:00
-- url     : https://prove2.me/submissions/e9d832c1-d044-4f2d-9122-0e81676e93d2

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_db.hex_b5.Thm_Formalism_L2_Host_HChar_resFin_mul
import Theorems.hex_f2.hex_15.Thm_Formalism_L2_Host_HChar_resFin_inv
import Theorems.hex_be.hex_a4.Thm_Formalism_L2_Host_HChar_resInf_mul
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
namespace ResEta
theorem _root_.solution {χ χ' : HChar L} (h : χ.ResEta F) (h' : χ'.ResEta F) : (χ' * χ⁻¹).TrivOn F :=
  ⟨fun v k => by rw [resFin_mul, resFin_inv, h.1, h'.1, mul_inv_cancel],
    fun w k => by rw [resInf_mul, resInf_inv, h.2, h'.2, mul_inv_cancel]⟩
end ResEta
end Formalism.L2.Host.HChar
