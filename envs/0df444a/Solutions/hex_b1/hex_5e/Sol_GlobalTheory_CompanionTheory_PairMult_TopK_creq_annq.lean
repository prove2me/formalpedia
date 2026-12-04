-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.TopK.creq_annq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:57:47.506354+00:00
-- url     : https://prove2.me/submissions/af59bec6-0684-4e73-8236-8f738d747e0d

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
import Theorems.hex_52.hex_29.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_annq_app
import Theorems.hex_5e.hex_fc.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_creq_app
import Theorems.hex_d6.hex_42.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_sgL_erase
import Theorems.hex_bf.hex_69.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_sgL_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory.CompanionTheory.PairMult
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopK
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.PairMult.TopK
theorem _root_.solution (l : Lt n) (x : Cq n V) (B : Finset (Lt n)) :
    creq l (annq l x) B = if l ∈ B then x B else 0 := by
  rw [creq_app]
  split_ifs with h
  · rw [annq_app, if_neg (notMem_erase l B), insert_erase h, sgL_erase, smul_smul, sgL_sq, one_smul]
  · rfl
end GlobalTheory.CompanionTheory.PairMult.TopK
