-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:19:24.897915+00:00
-- url     : https://prove2.me/submissions/d60f96b2-2603-447e-be46-e6295c95b0f7

import Mathlib
import Theorems.hex_7d.hex_5b.Thm_Kyprianou_Ch06_Bridges_survivalMonoV2
import Theorems.hex_96.hex_2b.Thm_Kyprianou_Ch06_Bridges_survivalInterV2
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    ({w : Omega | (t : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w}) ∧
    ({w : Omega | (s : WithTop NNReal) < life w} ∩ {w : Omega | (t : WithTop NNReal) < life w} =
    {w : Omega | ((s ⊔ t : NNReal) : WithTop NNReal) < life w}) := by
  exact ⟨Kyprianou.Ch06.Bridges.survivalMonoV2 life s t h,
    Kyprianou.Ch06.Bridges.survivalInterV2 life s t⟩
