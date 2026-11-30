-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.HChar.ResEta.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:21:38.488062+00:00
-- url     : https://prove2.me/submissions/d7f4bbab-003b-4334-9860-6efa5007194a

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Theorems.hex_fa.hex_16.Thm_GlobalTheory_Mem_Chr_HChar_resFin_mul
import Theorems.hex_1e.hex_91.Thm_GlobalTheory_Mem_Chr_HChar_resFin_inv
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_resInf_mul
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_Mem_Chr_HChar_resInf_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
open GlobalTheory.Mem.Chr.HChar
namespace GlobalTheory.Mem.Chr.HChar
namespace ResEta
theorem _root_.solution {χ χ' : HChar L} (h : χ.ResEta F) (h' : χ'.ResEta F) : (χ' * χ⁻¹).TrivOn F :=
  ⟨fun v k => by rw [resFin_mul, resFin_inv, h.1, h'.1, mul_inv_cancel],
    fun w k => by rw [resInf_mul, resInf_inv, h.2, h'.2, mul_inv_cancel]⟩
end ResEta
end GlobalTheory.Mem.Chr.HChar
