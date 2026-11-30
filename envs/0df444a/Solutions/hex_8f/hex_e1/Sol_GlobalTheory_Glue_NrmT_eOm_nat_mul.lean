-- Prove2me | solution 1 for GlobalTheory.Glue.NrmT.eOm_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:39:26.826668+00:00
-- url     : https://prove2.me/submissions/cb3d7319-e2f1-4558-a102-380128c02527

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_ff.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionFinsetProdZpowStatement
import Definitions.hex_1c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUniqueStatement
import Definitions.hex_f8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowSlashTPow
import Theorems.hex_cb.hex_e9.Thm_P2M_GlobalTheory_Glue_NrmT_eOm_add__38788ec0f4b8
import Theorems.hex_49.hex_33.Thm_P2M_GlobalTheory_Glue_NrmT_eOm_zero__d3d4c6639a2e
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.NrmT
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.Glue.NrmT
theorem _root_.solution (x : ℚ) (b : ℕ) : eOm ε (x * b) = eOm ε x ^ b := by
  induction b with
  | zero => simp only [Nat.cast_zero, mul_zero, pow_zero]; exact eOm_zero'
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, eOm_add', ih, pow_succ]
end GlobalTheory.Glue.NrmT
