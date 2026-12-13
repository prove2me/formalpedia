-- Prove2me | solution 2 for SP4Compression.sphereMap_nullhomotopic_of_compressAt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T07:55:01.461915+00:00
-- url     : https://prove2.me/submissions/87ffb3c0-df48-4818-b2f7-ba0407d9e75f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001
import Theorems.hex_11.hex_41.Thm_SP4Compression_sphereMap_nullhomotopic_of_genLoops_null_dim

set_option autoImplicit false

universe v

-- The logical step is a genuine proof.  The only transplanted ingredient is
-- the dimension-corrected cube/sphere descent in the child node.
theorem solution (Y : Type v) [TopologicalSpace Y]
    (m : ℕ) (a : C(OAI.UniversalFInfinity.Cellular.Sphere (m+1), Y))
    (p : OAI.UniversalFInfinity.Cellular.Sphere (m+1))
    (hcomp : SP4Compression.CellCompressible Y (a p)) :
    Nonempty (a.Homotopic (ContinuousMap.const _ (a p))) := by
  exact SP4Compression.sphereMap_nullhomotopic_of_genLoops_null_dim Y m a p
    (fun g => hcomp m g)
