-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.d10_comp_linearMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:40.352031+00:00
-- url     : https://prove2.me/submissions/9eee6e8f-e700-4410-86b9-42a836bf6286

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
import Theorems.hex_82.hex_cf.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_clinear_map_comm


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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
namespace GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
theorem _root_.solution {g m : ℕ} (L : Ext m →ₗ[ℂ] Ext m) {F : (Fin g → ℂ) → Ext m} {P : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F P) (v : Fin g → ℂ) :
    d10 (fun Q => L (F Q)) P v = L (d10 F P v) :=
  dz_clinear_map_comm ((L.restrictScalars ℝ).toContinuousLinearMap) (fun c w => L.map_smul c w) hF v
end GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
