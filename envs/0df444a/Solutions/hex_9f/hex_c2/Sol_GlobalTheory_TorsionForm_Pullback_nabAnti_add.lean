-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.nabAnti_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:49.339674+00:00
-- url     : https://prove2.me/submissions/a3093068-274d-4884-8629-91b7d340fdf2

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_59.hex_45.Thm_GlobalTheory_TorsionForm_Pullback_dbar_add_vector
import Theorems.hex_43.hex_75.Thm_GlobalTheory_TorsionForm_Pullback_hor_add
import Theorems.hex_cf.hex_21.Thm_GlobalTheory_TorsionForm_Pullback_connForm_add_vec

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
theorem _root_.solution (v w : E) : nabAnti τ s Q (v + w) = nabAnti τ s Q v + nabAnti τ s Q w := by
  simp only [nabAnti, hor_add, dbar_add_vector, connForm_add_vec]; abel
end GlobalTheory.TorsionForm.Pullback
