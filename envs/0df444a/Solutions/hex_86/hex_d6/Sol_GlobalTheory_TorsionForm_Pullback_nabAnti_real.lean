-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabAnti_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:50.938657+00:00
-- url     : https://prove2.me/submissions/7d859c60-ad37-4793-926d-1d3942c31fd6

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_8e.hex_5e.Thm_GlobalTheory_TorsionForm_Pullback_dbar_real_smul
import Theorems.hex_ba.hex_00.Thm_GlobalTheory_TorsionForm_Pullback_hor_real
import Theorems.hex_79.hex_75.Thm_GlobalTheory_TorsionForm_Pullback_connForm_real_vec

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (v : E) (r : ℝ) : nabAnti τ s Q (r • v) = r • nabAnti τ s Q v := by
  simp only [nabAnti, hor_real, dbar_real_smul, connForm_real_vec, smul_add]
end GlobalTheory.TorsionForm.Pullback
