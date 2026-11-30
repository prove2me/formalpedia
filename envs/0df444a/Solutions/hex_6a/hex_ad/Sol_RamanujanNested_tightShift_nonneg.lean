-- Prove2me | solution 1 for RamanujanNested.tightShift_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:00:02.854353+00:00
-- url     : https://prove2.me/submissions/bc5510e5-b382-48e8-8dd5-bceb333220ee

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {m : ℝ} (hm1 : m ≤ 1) : 0 ≤ tightShift m := by
  unfold tightShift
  rcases le_or_gt m 0 with hm0 | hm0
  · have hr_nonneg : (0:ℝ) ≤ Real.sqrt (5 * m ^ 2 + 4) := Real.sqrt_nonneg _
    linarith
  · have h3m_nonneg : (0:ℝ) ≤ 3 * m := by linarith
    have hsq_le : (3 * m) ^ 2 ≤ 5 * m ^ 2 + 4 := by nlinarith [hm1, hm0]
    have h3m_eq : 3 * m = Real.sqrt ((3 * m) ^ 2) := (Real.sqrt_sq h3m_nonneg).symm
    have hstep : Real.sqrt ((3 * m) ^ 2) ≤ Real.sqrt (5 * m ^ 2 + 4) :=
      Real.sqrt_le_sqrt hsq_le
    rw [← h3m_eq] at hstep
    linarith
end RamanujanNested
