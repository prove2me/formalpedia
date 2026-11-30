-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.frameExp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:32:52.620643+00:00
-- url     : https://prove2.me/submissions/762bf022-8209-42b9-bae4-c3985643b644

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution (r l : ℕ) (hl : l ≤ r + 1) : 2 * frameExp r l ≤ (2 * r + 2) ^ 2 := by
  unfold frameExp
  have h1 : ∑ a ∈ Finset.Icc 1 l, (r + 1 - a) ≤ ∑ a ∈ Finset.Icc 1 l, (r + 1) :=
    Finset.sum_le_sum (fun a _ => Nat.sub_le _ _)
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show l + 1 - 1 = l by omega] at h1
  have h3 : l * (r + 1) ≤ (r + 1) * (r + 1) := Nat.mul_le_mul_right _ hl
  nlinarith [h1, h3]
end GlobalTheory.LoopC.GramSize
