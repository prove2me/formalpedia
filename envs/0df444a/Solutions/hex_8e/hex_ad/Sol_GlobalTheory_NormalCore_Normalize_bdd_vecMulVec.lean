-- Prove2me | solution 1 for GlobalTheory.NormalCore.Normalize.bdd_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:05:31.803553+00:00
-- url     : https://prove2.me/submissions/ad7392e8-a34b-41a9-90f7-26ee6e63e39c

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.Normalize
theorem _root_.solution {A B : Type} {c c' : ValueGroupWithZero k} {a : A → k} {b : B → k}
    (ha : ∀ i, valuation k (a i) ≤ c) (hb : ∀ j, valuation k (b j) ≤ c') : Bdd (c * c') (vecMulVec a b) :=
  fun i j => by rw [vecMulVec_apply, map_mul]; exact mul_le_mul' (ha i) (hb j)
end GlobalTheory.NormalCore.Normalize
