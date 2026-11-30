-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.curvature_vertical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:55.311255+00:00
-- url     : https://prove2.me/submissions/ec7abd73-7774-42cb-90b1-68896524e090

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemann
import Theorems.hex_0a.hex_71.Thm_GlobalTheory_FlatVert_dflat_vert
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B)
    (z v w : Fin g → ℂ),
    om0 τ (b, z) ![(0, v), (0, w)] = riem (flatOf (τ b) v) (flatOf (τ b) w) := by
  intro E _ _ g B τ hτ b hb z v w
  have hv := GlobalTheory.FlatVert.dflat_vert hτ b hb z v
  have hw := GlobalTheory.FlatVert.dflat_vert hτ b hb z w
  show riem _ _ = _
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp [hv, hw]
end GlobalTheory.TorsionForm.FlatAcyc
