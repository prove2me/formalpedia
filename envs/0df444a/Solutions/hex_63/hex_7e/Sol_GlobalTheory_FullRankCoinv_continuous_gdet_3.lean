-- Prove2me | solution 3 for GlobalTheory.FullRankCoinv.continuous_gdet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:44.124264+00:00
-- url     : https://prove2.me/submissions/9f94ead6-4968-4a3b-b77b-d73dbbd3881b

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (n : ℕ) : Continuous (gdet : GL (Fin n) k → kˣ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
