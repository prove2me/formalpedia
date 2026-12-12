-- Prove2me | solution 1 for SP4Compression.homotopyGroup_pi_subsingleton_of_path
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T15:17:00.924643+00:00
-- url     : https://prove2.me/submissions/48b3b8f6-6342-461b-a471-80cde8d54767
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Theorems.hex_4e.hex_81.Thm_SP4Compression_homotopyGroup_pi_subsingleton_of_path_ge2

set_option autoImplicit false
set_option linter.style.haveILetI false

universe v

-- 目标 formal_statement（逐字匹配 SP4Compression.homotopyGroup_pi_subsingleton_of_path）
theorem solution (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (n : ℕ)
    (h : Subsingleton (HomotopyGroup.Pi n Y y)) :
    Subsingleton (HomotopyGroup.Pi n Y y') := by
  cases n with
  | zero =>
      -- π₀ 与基点无关：两端都同构到 ZerothHomotopy Y。
      letI : Subsingleton (HomotopyGroup.Pi 0 Y y) := h
      have hz : Subsingleton (ZerothHomotopy Y) :=
        Equiv.subsingleton (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y)).symm
      letI : Subsingleton (ZerothHomotopy Y) := hz
      exact Equiv.subsingleton (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y'))
  | succ n1 =>
      cases n1 with
      | zero =>
          -- π₁ 换基点：经基本群的换基点同构传递。
          letI : Subsingleton (HomotopyGroup.Pi 1 Y y) := h
          have hfy : Subsingleton (FundamentalGroup Y y) :=
            Equiv.subsingleton
              (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Y) (x := y)).symm.toEquiv
          letI : Subsingleton (FundamentalGroup Y y) := hfy
          have hfy' : Subsingleton (FundamentalGroup Y y') :=
            Equiv.subsingleton (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toEquiv
          letI : Subsingleton (FundamentalGroup Y y') := hfy'
          exact Equiv.subsingleton
            (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Y) (x := y')).toEquiv
      | succ k =>
          -- 次数 ≥ 2：Mathlib 无 whisker/collar，归约到移植子节点。
          exact SP4Compression.homotopyGroup_pi_subsingleton_of_path_ge2 Y y y' p k h
