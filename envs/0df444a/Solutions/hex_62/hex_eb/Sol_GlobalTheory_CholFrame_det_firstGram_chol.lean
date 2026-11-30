-- Prove2me | solution 1 for GlobalTheory.CholFrame.det_firstGram_chol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:13:43.515341+00:00
-- url     : https://prove2.me/submissions/ba5e7274-daaa-4e28-93d3-dcee46143859

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_59.hex_36.Thm_GlobalTheory_CholFrame_firstGram_chol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CholFrame
namespace GlobalTheory.CholFrame
theorem _root_.solution {N k : ℕ} (hk : k ≤ N) (S : Matrix (Fin N) (Fin N) ℂ)
    (hS : S.BlockTriangular id) :
    (firstGram hk (Sᵀ * Sᴴᵀ)).det =
      ∏ m : Fin k, S (Fin.castLE hk m) (Fin.castLE hk m) * conj (S (Fin.castLE hk m) (Fin.castLE hk m)) := by
  have ht : (firstGram hk S).BlockTriangular id := fun a b hab => hS (show Fin.castLE hk b < Fin.castLE hk a from hab)
  rw [firstGram_chol hk S hS, det_mul, det_transpose, det_transpose, det_conjTranspose,
    det_of_upperTriangular ht, Finset.prod_mul_distrib]
  congr 1
  rw [star_prod]
  rfl
end GlobalTheory.CholFrame
