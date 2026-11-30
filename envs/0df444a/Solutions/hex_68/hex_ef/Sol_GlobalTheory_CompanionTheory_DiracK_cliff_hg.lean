-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiracK.cliff_hg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:07:12.748398+00:00
-- url     : https://prove2.me/submissions/8c39b530-a692-4932-b6b8-c8b0619628f0

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector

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
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.DiracK
theorem _root_.solution {c : Fin n → Fin n → Matrix ι ι ℂ} (h : IsCliff c) (a b d e : Fin n) :
    c a b * c d e + c d e * c a b = if a = e ∧ b = d then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
  rw [h.1]
  split_ifs
  · rw [two_smul, one_add_one_eq_two]
  · rfl
end GlobalTheory.CompanionTheory.DiracK
