-- Prove2me | solution 1 for GlobalTheory.NormalCore.Normalize.bdd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:05:16.985485+00:00
-- url     : https://prove2.me/submissions/ab2e019c-7df2-4230-a267-3763a5578e6b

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
theorem _root_.solution {A B C : Type} [Fintype B] {c c' : ValueGroupWithZero k} {X : Matrix A B k} {Y : Matrix B C k}
    (hX : Bdd c X) (hY : Bdd c' Y) : Bdd (c * c') (X * Y) := fun i j =>
  Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_mul' (hX i l) (hY l j)
end GlobalTheory.NormalCore.Normalize
