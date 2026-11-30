-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.indexedExcursionDepthTerminalShapeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:47:06.612133+00:00
-- url     : https://prove2.me/submissions/92f1c16b-0256-424e-8066-1ebc405f603a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The indexed excursion has its prescribed interior depth and stopped
terminal shape, provided its finite recovery value is nonnegative. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (z : ExcursionMarkDataV2)
    (hz : indexedExcursionDataV2 X L s w = some z)
    (hn : z.2.1 ≠ ⊤ → 0 ≤ z.1 (z.2.1.untopD 0)) :
    z.2.2.1 = (⨆ r : {r : NNReal // 0 < r ∧
      (r : WithTop NNReal) < z.2.1}, ENNReal.ofReal (-z.1 r.1)) ∧
    (if z.2.1 = ⊤ then z.2.2.2 = none else
      let b := z.2.1.untopD 0
      0 ≤ z.1 b ∧ z.2.2.2 = some (z.1 b).toNNReal ∧
      ∀ r : NNReal, b ≤ r → z.1 r = z.1 b) := by
  unfold indexedExcursionDataV2 at hz
  dsimp only at hz
  split at hz
  next hab =>
    injection hz with he
    subst z
    refine ⟨rfl, ?_⟩
    dsimp only
    split
    · rfl
    next h =>
      have hn' := hn (by
        simp only [h, if_false]
        exact WithTop.coe_ne_top)
      simp only [h, if_false] at hn'
      refine ⟨hn', rfl, ?_⟩
      intro r hr
      rw [if_pos ⟨WithTop.coe_ne_top, hr⟩, if_pos ⟨WithTop.coe_ne_top, le_rfl⟩]
  next => contradiction
