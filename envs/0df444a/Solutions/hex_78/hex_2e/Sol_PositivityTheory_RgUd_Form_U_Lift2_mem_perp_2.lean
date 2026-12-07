-- Prove2me | solution 2 for PositivityTheory.RgUd.Form.U.Lift2.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:11.817025+00:00
-- url     : https://prove2.me/submissions/b640eca5-0783-4800-a347-416b3c3db5d4

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_d4.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_SmoothCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (ψ : AddChar k Circle) {n : ℕ} (A : AddSubgroup (Fin n → k)) (ξ : Fin n → k) :
    ξ ∈ perp ψ A ↔ ∀ a ∈ A, ψ (ξ ⬝ᵥ a) = 1 := by 
  exact Iff.rfl
