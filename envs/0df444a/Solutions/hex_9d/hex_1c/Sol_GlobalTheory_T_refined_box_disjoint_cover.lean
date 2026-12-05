-- Prove2me | solution 1 for GlobalTheory.T.refined_box_disjoint_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:25.197515+00:00
-- url     : https://prove2.me/submissions/d0f3914d-9a82-4238-b0e9-3746c9f5a0d5

import Mathlib
import Definitions.hex_e7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCover
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCoverStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3c.hex_43.Thm_GlobalTheory_NormalCore_ebox_eq_biUnion_disjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [Fintype D] (ϖ : kˣ), IsUnif ϖ → ∀ (r r' : A → D → ℕ), (∀ i j, r i j ≤ r' i j) → ∃ S : Finset (Matrix A D k), ∀ C : Matrix A D k, ebox ϖ C r = (⋃ x ∈ S, ebox ϖ (C + x) r') ∧ (↑S : Set (Matrix A D k)).PairwiseDisjoint (fun x => ebox ϖ (C + x) r') := by
  first | exact @GlobalTheory.NormalCore.ebox_eq_biUnion_disjoint | exact GlobalTheory.NormalCore.ebox_eq_biUnion_disjoint | (intros; apply GlobalTheory.NormalCore.ebox_eq_biUnion_disjoint <;> assumption)
end _root_.GlobalTheory.T
