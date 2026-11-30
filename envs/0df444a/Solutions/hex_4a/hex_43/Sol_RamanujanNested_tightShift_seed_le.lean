-- Prove2me | solution 1 for RamanujanNested.tightShift_seed_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:30.665086+00:00
-- url     : https://prove2.me/submissions/070cea18-0a6a-49ad-9e23-6966ba8ebdc7

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    1 ≤ 2 * m + tightShift m := by
  unfold tightShift
  have h2m_nonneg : (0:ℝ) ≤ 2 - m := by linarith
  have hsq : (2 - m) ^ 2 ≤ 5 * m ^ 2 + 4 := by nlinarith [hm, hm1]
  have hstep : Real.sqrt ((2 - m) ^ 2) ≤ Real.sqrt (5 * m ^ 2 + 4) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq h2m_nonneg] at hstep
  linarith
end RamanujanNested
