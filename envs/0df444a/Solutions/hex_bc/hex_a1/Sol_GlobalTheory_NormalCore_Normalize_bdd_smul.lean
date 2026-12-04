-- Prove2me | solution 1 for GlobalTheory.NormalCore.Normalize.bdd_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:05:22.607987+00:00
-- url     : https://prove2.me/submissions/d23a1551-70c4-4894-ac1b-a5b316822df5

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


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
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] {A B : Type} {c : ValueGroupWithZero k} {X : Matrix A B k} (hX : Bdd c X)
    {a : k} (ha : valuation k a ≤ 1) : Bdd c (a • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact (mul_le_mul' ha (hX i j)).trans_eq (one_mul _)
end GlobalTheory.NormalCore.Normalize
