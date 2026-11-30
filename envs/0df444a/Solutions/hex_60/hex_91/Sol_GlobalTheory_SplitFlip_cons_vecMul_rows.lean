-- Prove2me | solution 1 for GlobalTheory.SplitFlip.cons_vecMul_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:40:20.349141+00:00
-- url     : https://prove2.me/submissions/a14c5a97-cbdb-4123-bcf4-5e110eb4656c

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable {n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SplitFlip
theorem _root_.solution (u : k) (c : Fin n → k) (Y : Matrix (Fin (n + 1)) D k) :
    (Fin.cons u c : Fin (n + 1) → k) ᵥ* Y = u • Y.row 0 + c ᵥ* Y.submatrix Fin.succ id := by
  funext j
  simp [vecMul, dotProduct, Fin.sum_univ_succ]
end GlobalTheory.SplitFlip
