-- Prove2me | solution 1 for GlobalTheory.SplitFlip.vecMul_mem_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:07:06.573911+00:00
-- url     : https://prove2.me/submissions/a862f343-4792-42f1-9d6f-4bfc512f7f8e

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_68.hex_94.Thm_GlobalTheory_SplitFlip_smul_mem_of_int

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
namespace GlobalTheory.SplitFlip
theorem _root_.solution {A : Type*} [Fintype A] {Λ : Submodule 𝒪[k] (D → k)} {Y : Matrix A D k}
    (hY : Y ∈ matLat A Λ) {c : A → k} (hc : ∀ i, c i ∈ 𝒪[k]) : c ᵥ* Y ∈ Λ := by
  rw [vecMul_eq_sum]
  exact Λ.sum_mem fun i _ => smul_mem_of_int (hc i) (hY i)
end GlobalTheory.SplitFlip
