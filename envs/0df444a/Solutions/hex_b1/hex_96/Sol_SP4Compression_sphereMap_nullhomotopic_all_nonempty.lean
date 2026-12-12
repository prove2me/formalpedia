-- Prove2me | solution 1 for SP4Compression.sphereMap_nullhomotopic_all_nonempty
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T13:54:43.448664+00:00
-- url     : https://prove2.me/submissions/5a1325f1-4493-40cd-813c-39cdffaf3219
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001
import Theorems.hex_ee.hex_b8.Thm_SP4Compression_sphereMap_posDim_nullhomotopic

set_option autoImplicit false

universe v

theorem solution (Y : Type v) [TopologicalSpace Y]
    (hY : Nonempty Y) (hall : ∀ y : Y, SP4Compression.CellCompressible Y y) :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      ∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z)) := by
  intro n a
  cases n with
  | zero =>
      rcases hY with ⟨z⟩
      refine ⟨z, ?_⟩
      have heq : a = ContinuousMap.const (OAI.UniversalFInfinity.Cellular.Sphere 0) z := by
        ext x
        exact isEmptyElim x
      rw [heq]
      exact ⟨ContinuousMap.Homotopic.refl (ContinuousMap.const (OAI.UniversalFInfinity.Cellular.Sphere 0) z)⟩
  | succ m =>
      exact SP4Compression.sphereMap_posDim_nullhomotopic Y hall m a
