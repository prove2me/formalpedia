-- Prove2me | solution 1 for SP4Compression.homotopyGroup_pi_subsingleton_of_path_ge2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T07:37:08.917023+00:00
-- url     : https://prove2.me/submissions/61e675cf-4492-408b-829a-17e9be1642f3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Theorems.hex_89.hex_11.Thm_SP4Compression_homotopyGroup_pi_changeBase_equiv_ge2

set_option autoImplicit false

universe v

-- ge2 leaf: the logical part is proved; only the change-of-basepoint equivalence is transplanted.
theorem solution (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (k : ℕ)
    (h : Subsingleton (HomotopyGroup.Pi (k + 2) Y y)) :
    Subsingleton (HomotopyGroup.Pi (k + 2) Y y') := by
  let e := Classical.choice
    (SP4Compression.homotopyGroup_pi_changeBase_equiv_ge2 Y y y' p k)
  exact Equiv.subsingleton e.symm
