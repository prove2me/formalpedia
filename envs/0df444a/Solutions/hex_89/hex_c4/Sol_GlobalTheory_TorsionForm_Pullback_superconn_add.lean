-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.superconn_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:19.92898+00:00
-- url     : https://prove2.me/submissions/aa5888a9-5b5e-4be0-9430-6d1d5f21668c

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_TorsionForm_Pullback_contr_add
import Theorems.hex_07.hex_23.Thm_GlobalTheory_TorsionForm_Pullback_connForm_add
import Theorems.hex_b1.hex_91.Thm_GlobalTheory_TorsionForm_Pullback_dz_add_function
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_TorsionForm_Pullback_dbar_add_function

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
variable {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (hs : DifferentiableAt ℝ s P) (ht : DifferentiableAt ℝ t P) :
    superconn τ h β u (fun Q => s Q + t Q) P = superconn τ h β u s P + superconn τ h β u t P := by
  simp only [superconn, nablaE, dbarV, dbarAdj, pointDifference, dz_add_function hs ht, dbar_add_function hs ht,
    connForm_add, contr_add, wedge_add, smul_add, Finset.sum_add_distrib, neg_add, add_smul]
  abel
end GlobalTheory.TorsionForm.Pullback
