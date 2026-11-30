-- Prove2me | solution 1 for GlobalTheory.SuperconnLinear.connection_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:22:04.78785+00:00
-- url     : https://prove2.me/submissions/65c5b235-a479-4356-8a4d-5c65b656e280

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_SuperconnLinear_d10_smul
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
variable {F G : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.SuperconnLinear
theorem _root_.solution (hF : DifferentiableAt ℝ F P) (c : ℂ) (v : Pt E g) :
    pointDifference h (fun Q => c • F Q) P v = c • pointDifference h F P v := by
  simp only [pointDifference, d10_smul hF, smul_add]
  rw [smul_comm c]
end GlobalTheory.SuperconnLinear
