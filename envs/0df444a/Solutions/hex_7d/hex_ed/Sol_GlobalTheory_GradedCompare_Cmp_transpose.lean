-- Prove2me | solution 1 for GlobalTheory.GradedCompare.Cmp.transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:58:12.092246+00:00
-- url     : https://prove2.me/submissions/58e7c050-74d2-47d7-be47-4d682199b627

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedCompare
open Matrix GlobalTheory.GradedNorm GlobalTheory.LieMet ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
variable {n : ℕ}
namespace GlobalTheory.GradedCompare
namespace Cmp
theorem _root_.solution {m : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : Cmp m A B) : Cmp m Aᵀ Bᵀ := by
  refine ⟨?_, ?_⟩
  · have := h.1.transpose
    rwa [transpose_sub, transpose_smul] at this
  · have := h.2.transpose
    rwa [transpose_sub, transpose_smul] at this
end Cmp
end GlobalTheory.GradedCompare
