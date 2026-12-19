-- Prove2me | solution 1 for OAI.DimensionTen.phiTwo_ppt
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:44:17.103095+00:00
-- url     : https://prove2.me/submissions/fe7e4c7c-7d6a-47c5-8f30-d06a66f6d28e

import Theorems.hex_dc.hex_7f.Thm_OAI_DimensionTen_main_pair

open Matrix Complex
open scoped Matrix ComplexOrder

/-- `PPT phiTwo` is the fourth conjunct of the already-proved `OAI.DimensionTen.main_pair`,
transported along that theorem's own identification `Φ₂ = phiTwo`. -/
theorem solution : OAI.DimensionTen.PPT OAI.DimensionTen.phiTwo := by
  obtain ⟨Φ₁, Φ₂, -, h2, -, hppt2, -⟩ := OAI.DimensionTen.main_pair
  exact h2 ▸ hppt2
