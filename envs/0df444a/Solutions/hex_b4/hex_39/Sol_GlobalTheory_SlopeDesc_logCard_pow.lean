-- Prove2me | solution 1 for GlobalTheory.SlopeDesc.logCard_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:18:07.023718+00:00
-- url     : https://prove2.me/submissions/12395b22-a526-45e9-b340-81b6142b0b06

import Mathlib
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Theorems.hex_4c.hex_88.Thm_GlobalTheory_CompHt_logCard_coe
import Theorems.hex_84.hex_d3.Thm_GlobalTheory_CompHt_logCard_top
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open Filter
open scoped ENNReal
open GlobalTheory.CompHt
namespace GlobalTheory.SlopeDesc
theorem _root_.solution (m : ℕ∞) {d : ℕ} (hd : d ≠ 0) : logCard (m ^ d) = d * logCard m := by
  induction m using ENat.recTopCoe with
  | top => rw [ENat.top_pow hd, logCard_top, ENNReal.mul_top (Nat.cast_ne_zero.2 hd)]
  | coe m => rw [← Nat.cast_pow, logCard_coe, logCard_coe, Nat.cast_pow, Real.log_pow,
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
end GlobalTheory.SlopeDesc
