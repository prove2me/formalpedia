-- Prove2me | solution 1 for SP4Compression.sphereMap_nullhomotopic_of_compressAt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T07:40:33.271618+00:00
-- url     : https://prove2.me/submissions/de6c4c1a-3272-4644-8629-f7685a458c8e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001
import Theorems.hex_be.hex_74.Thm_SP4Compression_sphereMap_nullhomotopic_of_genLoops_null

set_option autoImplicit false

universe v

-- compressAt leaf: the CellCompressible-definition unfolding is a real proof;
-- only the sphere/cube geometric descent is transplanted.
theorem solution (Y : Type v) [TopologicalSpace Y]
    (m : ℕ) (a : C(OAI.UniversalFInfinity.Cellular.Sphere (m+1), Y))
    (p : OAI.UniversalFInfinity.Cellular.Sphere (m+1))
    (hcomp : SP4Compression.CellCompressible Y (a p)) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  exact SP4Compression.sphereMap_nullhomotopic_of_genLoops_null Y m a p
    (fun g => hcomp (m+1) g)
