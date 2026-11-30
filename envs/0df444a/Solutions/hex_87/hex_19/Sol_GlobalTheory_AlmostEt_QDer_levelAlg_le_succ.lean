-- Prove2me | solution 1 for GlobalTheory.AlmostEt.QDer.levelAlg_le_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:02:04.904978+00:00
-- url     : https://prove2.me/submissions/4073bee3-7786-4a0b-8798-7048a685e865

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_87.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatibleStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosure
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_AlmostEt_QDer_zS_succ_pow
import Theorems.hex_96.hex_28.Thm_GlobalTheory_AlmostEt_QDer_qS_succ_pow
import Theorems.hex_3d.hex_37.Thm_GlobalTheory_AlmostEt_QDer_zS_mem_levelAlg
import Theorems.hex_ba.hex_53.Thm_GlobalTheory_AlmostEt_QDer_qS_mem_levelAlg
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_AlmostEt_Inhab_qS_succ_pow
import Theorems.hex_16.hex_a6.Thm_GlobalTheory_AlmostEt_Inhab_zS_succ_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.QDer
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.QDer
theorem _root_.solution (T : Tower p Ω) (m : ℕ) : levelAlg T m ≤ levelAlg T (m + 1) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl)
  · rw [← zS_succ_pow]; exact pow_mem (zS_mem_levelAlg T _) _
  · rw [← qS_succ_pow]; exact pow_mem (qS_mem_levelAlg T _) _
end GlobalTheory.AlmostEt.QDer
