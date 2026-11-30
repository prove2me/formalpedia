-- Prove2me | solution 1 for P2M_GlobalTheory_GamMul_Hom_dg_mul__531f04621465
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:38:46.63714+00:00
-- url     : https://prove2.me/submissions/fd506b15-8dc2-4c56-a5ba-a47bad4d5231

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
import Theorems.hex_63.hex_e4.Thm_GlobalTheory_GamMul_Hom_blk_mul
import Theorems.hex_71.hex_a8.Thm_GlobalTheory_GamMul_Hom_dg_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Hom
variable {R : Type} [CommRing R]
namespace GlobalTheory.GamMul.Hom
theorem _root_.solution (n o : ℕ) {p : ℕ} (hp : o + p ≤ n) (g g' : GL (Fin p) R) :
    dg n o (g * g') = dg n o g * dg n o g' := by
  apply Units.ext
  rw [Units.val_mul, dg_coe n o _ hp, dg_coe n o _ hp, dg_coe n o _ hp, blk_mul n o p hp, Units.val_mul]
end GlobalTheory.GamMul.Hom
