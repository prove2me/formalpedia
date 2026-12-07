-- Prove2me | solution 2 for GlobalTheory.NormalCore.dgl_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:40:34.9609+00:00
-- url     : https://prove2.me/submissions/9467650f-44a0-416b-bc37-b6dcfba663f3

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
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
open GlobalTheory GlobalTheory.NormalCore
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {m : ℕ} (i₀ : Fin m) (t : kˣ) :
    (dgl i₀ t).1 = diagonal (Function.update (1 : Fin m → k) i₀ (t : k)) := by 
  rfl
