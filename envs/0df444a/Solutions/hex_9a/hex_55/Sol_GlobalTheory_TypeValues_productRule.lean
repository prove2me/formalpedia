-- Prove2me | solution 1 for GlobalTheory.TypeValues.productRule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:44:11.141162+00:00
-- url     : https://prove2.me/submissions/c72bb426-b64f-45e1-9021-eac12a52ca36

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Theorems.hex_02.hex_e8.Thm_GlobalTheory_Mem_Chr_CharModel_productRule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.TypeValues
theorem _root_.solution (χ : HChar L) : χ.ProductRule :=
  GlobalTheory.Mem.Chr.CharModel.productRule (F := L) ⟨χ.1, χ.2⟩
end GlobalTheory.TypeValues
