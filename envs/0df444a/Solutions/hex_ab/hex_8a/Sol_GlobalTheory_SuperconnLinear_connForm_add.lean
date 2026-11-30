-- Prove2me | solution 1 for GlobalTheory.SuperconnLinear.connForm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:36.420666+00:00
-- url     : https://prove2.me/submissions/9bada587-ddd7-4bef-b55d-e7847b9a462e

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
import Theorems.hex_10.hex_c6.Thm_GlobalTheory_SuperconnLinear_wedge_add
import Theorems.hex_27.hex_a0.Thm_GlobalTheory_SuperconnLinear_contr_add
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
namespace GlobalTheory.SuperconnLinear
theorem _root_.solution (b v : E) (w w' : Ext (n + n + g)) :
    connForm (n := n) τ b v (w + w') = connForm τ b v w + connForm τ b v w' := by
  simp [connForm, contr_add, wedge_add, smul_add, Finset.sum_add_distrib]
end GlobalTheory.SuperconnLinear
