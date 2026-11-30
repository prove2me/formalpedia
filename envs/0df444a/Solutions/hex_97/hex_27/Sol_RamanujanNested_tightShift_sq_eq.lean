-- Prove2me | solution 1 for RamanujanNested.tightShift_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:32.981798+00:00
-- url     : https://prove2.me/submissions/f9edeb36-a05b-438c-b124-12886d552222

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (m : ℝ) :
    (tightShift m) ^ 2 + 3 * m * (tightShift m) + m ^ 2 = 1 := by
  have hnn : (0:ℝ) ≤ 5 * m ^ 2 + 4 := by nlinarith [sq_nonneg m]
  have hr2 : Real.sqrt (5 * m ^ 2 + 4) ^ 2 = 5 * m ^ 2 + 4 := Real.sq_sqrt hnn
  unfold tightShift
  nlinarith [hr2]
end RamanujanNested
