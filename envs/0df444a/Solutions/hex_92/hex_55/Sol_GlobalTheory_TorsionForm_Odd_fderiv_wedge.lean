-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Odd.fderiv_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:11.16681+00:00
-- url     : https://prove2.me/submissions/d4dfb996-2aa8-451d-a963-b67777b75a30

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm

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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Odd
theorem _root_.solution {m : ℕ} (k : Fin m) {σ : Pt E g → Ext m} {P : Pt E g}
    (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    fderiv ℝ (fun Q => wedge k (σ Q)) P v = wedge k (fderiv ℝ σ P v) := by
  have e := (((wedgeL k).restrictScalars ℝ).hasFDerivAt (x := σ P)).comp P hσ.hasFDerivAt
  rw [show (fun Q => wedge k (σ Q)) = ((wedgeL k).restrictScalars ℝ) ∘ σ from rfl, e.fderiv]
  rfl
end GlobalTheory.TorsionForm.Odd
