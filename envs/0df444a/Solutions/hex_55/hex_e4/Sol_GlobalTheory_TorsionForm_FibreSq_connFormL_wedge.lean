-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.connFormL_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:40:50.224136+00:00
-- url     : https://prove2.me/submissions/57325d5d-b11d-4b31-8dbf-05dd0097438c

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_TorsionForm_FibreSq_contr_wedge_of_ne
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_6b.hex_cb.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_wedge
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (b v : E) {i : Fin (n + n + g)}
    (hi : ∀ a, i ≠ dzb n a) (w : Ext (n + n + g)) :
    connFormL τ b v (wedgeL i w) = wedgeL i (connFormL τ b v w) := by
  simp only [connFormL, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have : contrL (dzb n a) (wedgeL i w) = -wedgeL i (contrL (dzb n a) w) := contr_wedge_of_ne (hi a) w
  rw [this, map_neg]
  simp only [wedgeL_apply]
  rw [FlatAcyc.wedge_wedge, neg_neg]
end GlobalTheory.TorsionForm.FibreSq
