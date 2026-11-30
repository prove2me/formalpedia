-- Prove2me | solution 1 for GlobalTheory.TamOne.complexConj_smul_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:04:24.301139+00:00
-- url     : https://prove2.me/submissions/4e0ff592-bde7-4423-a8b2-33684085623f

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
import Theorems.hex_32.hex_68.Thm_GlobalTheory_TamOne_complexConj_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation3 "K⁺" => maximalRealSubfield E
attribute [local instance] galGroup_int
namespace GlobalTheory.TamOne
theorem _root_.solution (P : Ideal (𝓞 E)) :
    IsCMField.complexConj E • P = P.comap (IsCMField.ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap,
    inv_eq_of_mul_eq_one_right complexConj_mul_self]
  rfl
end GlobalTheory.TamOne
