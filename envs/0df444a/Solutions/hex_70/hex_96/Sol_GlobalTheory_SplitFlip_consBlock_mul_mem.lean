-- Prove2me | solution 1 for GlobalTheory.SplitFlip.consBlock_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:28.186208+00:00
-- url     : https://prove2.me/submissions/c488a73f-4d5d-457c-bb7b-ddf5bb0d53c8

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_60.hex_91.Thm_GlobalTheory_SplitFlip_cons_vecMul_rows
import Theorems.hex_e9.hex_33.Thm_GlobalTheory_SplitFlip_mem_matLat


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
namespace GlobalTheory.SplitFlip
theorem _root_.solution {Λ : Submodule 𝒪[k] (D → k)} (u : k) (c : Fin n → k) (γ : Matrix (Fin n) (Fin n) k)
    (Y : Matrix (Fin (n + 1)) D k) : consBlock u c γ * Y ∈ matLat _ Λ ↔
      γ * Y.submatrix Fin.succ id ∈ matLat _ Λ ∧ u • Y.row 0 + c ᵥ* Y.submatrix Fin.succ id ∈ Λ := by
  rw [mem_matLat, mem_matLat, Fin.forall_fin_succ, and_comm, ← cons_vecMul_rows]
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  have : (consBlock u c γ * Y).row i.succ = (γ * Y.submatrix Fin.succ id).row i := by
    funext j; simp [consBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [this]
end GlobalTheory.SplitFlip
