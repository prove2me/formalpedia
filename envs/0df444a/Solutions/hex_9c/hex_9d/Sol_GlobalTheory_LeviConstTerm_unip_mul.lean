-- Prove2me | solution 1 for GlobalTheory.LeviConstTerm.unip_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:18:35.968455+00:00
-- url     : https://prove2.me/submissions/e1c0b8ba-47a7-49ce-b7f6-6edb5fb13f5a

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
import Theorems.hex_ff.hex_cc.Thm_GlobalTheory_LeviConstTerm_nilM_conjN
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviConstTerm
variable {R : Type} [CommRing R] {a r : ℕ}
namespace GlobalTheory.LeviConstTerm
theorem _root_.solution (m : GL (Fin a) R) (hm : IsBlockSL2Embedding r m.val) (hm' : IsBlockSL2Embedding r m⁻¹.val) (x : BlockIx a r → R) :
    unip x * m = m * unip (conjN m⁻¹.val m.val x) := by
  apply Units.ext
  change (1 + nilM x) * m.val = m.val * (1 + nilM (conjN m⁻¹.val m.val x))
  rw [nilM_conjN hm' hm, mul_add, add_mul, one_mul, mul_one, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
end GlobalTheory.LeviConstTerm
