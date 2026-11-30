-- Prove2me | solution 1 for GlobalTheory.QNorm.relIndex_sqs_sUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T21:35:11.854954+00:00
-- url     : https://prove2.me/submissions/b31c63e8-d7bc-40a6-be47-1c54fa093814

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_a3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IndexSqsTopOfFgStatement
import Definitions.hex_5f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFgStatement
import Definitions.hex_4c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSUnitsNumberFieldAddOneStatement
import Definitions.hex_02.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberField
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_QNorm_sqs_subgroupOf_self
import Theorems.hex_6a.hex_ff.Thm_GlobalTheory_QNorm_card_sq_eq_one_sUnits
import Theorems.hex_43.hex_d7.Thm_GlobalTheory_T_finrank_sUnitsNumberField_add_one
import Theorems.hex_94.hex_4f.Thm_GlobalTheory_T_index_sqs_of_fg
import Theorems.hex_54.hex_a7.Thm_GlobalTheory_T_sUnitsNumberField_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm
open scoped WithZero
open GlobalTheory GlobalTheory.QNorm
namespace GlobalTheory.QNorm
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))), (sqs (sUnits F S)).relIndex (sUnits F S) = 2 ^ (S.card + Fintype.card (InfinitePlace F)) := by
  intro F _ _ S
  haveI := GlobalTheory.T.sUnitsNumberField_fg F S
  rw [Subgroup.relIndex, sqs_subgroupOf_self, GlobalTheory.T.index_sqs_of_fg, card_sq_eq_one_sUnits,
    ← GlobalTheory.T.finrank_sUnitsNumberField_add_one F S, pow_succ]
end GlobalTheory.QNorm
