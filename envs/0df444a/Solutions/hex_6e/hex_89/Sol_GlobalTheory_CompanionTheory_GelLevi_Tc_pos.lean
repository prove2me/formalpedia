-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelLevi.Tc_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:21:10.422209+00:00
-- url     : https://prove2.me/submissions/6fd8bace-8808-4e78-bdb7-672f85a0800b

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
import Theorems.hex_01.hex_5f.Thm_GlobalTheory_CompanionTheory_GelLevi_Rd_nil
import Theorems.hex_16.hex_cc.Thm_GlobalTheory_CompanionTheory_GelLevi_Eu_eq_zero
import Theorems.hex_58.hex_28.Thm_GlobalTheory_CompanionTheory_RCalc_Tc_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.GelLevi
theorem _root_.solution (blk : Fin n → ℕ) (s : Bool) (a b : Fin n) (hab : blk a < blk b) :
    ∀ x ∈ nilF V blk, RCalc.Tc (RCalc.DA n V) s a b x ∈ levZ V blk := by
  intro x hx g hg hb
  rw [RCalc.Tc_apply _ _ _ _ hg]
  have hs : ∀ z : ℂ, ∀ c d, ¬ blk c < blk d → (Matrix.single a b z : Mat n) c d = 0 := by
    intro z c d hcd
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hcd hab
  exact Eu_eq_zero s a b (Rd_nil blk x.2.1 hx hg hb (hs _)) (Rd_nil blk x.2.1 hx hg hb (hs _))
end GlobalTheory.CompanionTheory.GelLevi
