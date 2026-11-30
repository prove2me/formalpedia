-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.d01_apply_zero_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:37.796522+00:00
-- url     : https://prove2.me/submissions/925d507d-8efd-4bbb-92a3-11bfec9e9be0

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution (φ : E → ℂ) (b : E) : d01 φ b 0 = 0 := by simp [d01]
end GlobalTheory.TorsionForm.Leibniz
