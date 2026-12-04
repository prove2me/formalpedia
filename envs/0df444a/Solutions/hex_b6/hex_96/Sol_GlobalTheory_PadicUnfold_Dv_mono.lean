-- Prove2me | solution 1 for GlobalTheory.PadicUnfold.Dv.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:14.004766+00:00
-- url     : https://prove2.me/submissions/c8b9ee47-211e-4b26-8831-3aedcae44605

import Mathlib
import Definitions.hex_44.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnfoldedLatticeData
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM
import Theorems.hex_df.hex_f7.Thm_GlobalTheory_PadicUnfold_g_ne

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
namespace GlobalTheory.PadicUnfold
namespace Dv
theorem _root_.solution {a b : ℤ} {x : ℚ_[g]} (h : a ≤ b) (hx : Dv g b x) : Dv g a x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Int.le.dest h
  exact ⟨(g : ℤ_[g]) ^ k * u, by rw [zpow_add₀ g_ne]; push_cast; rw [zpow_natCast]; ring⟩
end Dv
end GlobalTheory.PadicUnfold
