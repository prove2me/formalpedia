-- Prove2me | solution 1 for GlobalTheory.PadicUnfold.Dv.pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:22:00.85232+00:00
-- url     : https://prove2.me/submissions/747f9654-98b9-47f3-bd9a-bc8c5c431a88

import Mathlib
import Definitions.hex_44.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnfoldedLatticeData
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicUnfold
open Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.UnfoldedLatticeData
variable {g : ℕ} [Fact g.Prime]
theorem solution (a : ℤ) : Dv g a ((g : ℚ_[g]) ^ a) := by
  exact ⟨1, by simp⟩
