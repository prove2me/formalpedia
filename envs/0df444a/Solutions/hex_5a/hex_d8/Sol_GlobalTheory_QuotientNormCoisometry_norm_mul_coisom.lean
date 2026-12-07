-- Prove2me | solution 1 for GlobalTheory.QuotientNormCoisometry.norm_mul_coisom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:53.441183+00:00
-- url     : https://prove2.me/submissions/92b96a97-545c-4cfd-b353-644defd959be

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormula
import Definitions.hex_49.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitePartIdentity
import Theorems.hex_22.hex_a0.Thm_GlobalTheory_QuotientNormCoisometry_norm_one_le
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.QuotientNormCoisometry
namespace GlobalTheory.QuotientNormCoisometry
theorem _root_.solution {m k l : ℕ} (T : Matrix (Fin m) (Fin k) ℂ) (W : Matrix (Fin k) (Fin l) ℂ)
    (hW : W * Wᴴ = 1) : ‖T * W‖ = ‖T‖ := by
  have hWt : ‖Wᴴ‖ ≤ 1 := by
    have h1 : ‖Wᴴ‖ * ‖Wᴴ‖ = ‖W * Wᴴ‖ := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose]
    rw [hW] at h1
    nlinarith [norm_nonneg Wᴴ, norm_one_le (k := k)]
  have hW1 : ‖W‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose] at hWt
  apply le_antisymm
  · calc ‖T * W‖ ≤ ‖T‖ * ‖W‖ := l2_opNorm_mul _ _
      _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hW1
  · calc ‖T‖ = ‖T * W * Wᴴ‖ := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
      _ ≤ ‖T * W‖ * ‖Wᴴ‖ := l2_opNorm_mul _ _
      _ ≤ ‖T * W‖ := mul_le_of_le_one_right (norm_nonneg _) hWt
end GlobalTheory.QuotientNormCoisometry
