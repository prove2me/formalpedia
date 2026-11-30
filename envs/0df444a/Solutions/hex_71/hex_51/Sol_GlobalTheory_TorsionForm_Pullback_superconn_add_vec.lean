-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.superconn_add_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:20.895154+00:00
-- url     : https://prove2.me/submissions/47094afa-7ded-4d8f-a804-a55024f125be

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_20.hex_40.Thm_GlobalTheory_TorsionForm_Pullback_nablaE_eq_sum
import Theorems.hex_0e.hex_be.Thm_GlobalTheory_TorsionForm_Pullback_nabPiece_add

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
theorem _root_.solution (β δ : Fin n → E) (u : ℝ) :
    superconn τ h (fun i => β i + δ i) u s Q =
      superconn τ h β u s Q + ∑ i, nabPiece τ h s Q i (δ i) := by
  simp only [superconn, nablaE_eq_sum, nabPiece_add, Finset.sum_add_distrib]; abel
end GlobalTheory.TorsionForm.Pullback
