-- Prove2me | solution 1 for OAI.DimensionTen.phiOne_ppt
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:44:16.449731+00:00
-- url     : https://prove2.me/submissions/1842f267-4f22-47dd-9546-30160b574436

import Theorems.hex_dc.hex_7f.Thm_OAI_DimensionTen_main_pair

open Matrix Complex
open scoped Matrix ComplexOrder

/-- `PPT phiOne` is the third conjunct of the already-proved `OAI.DimensionTen.main_pair`,
transported along that theorem's own identification `Φ₁ = phiOne`. -/
theorem solution : OAI.DimensionTen.PPT OAI.DimensionTen.phiOne := by
  obtain ⟨Φ₁, Φ₂, h1, -, hppt1, -, -⟩ := OAI.DimensionTen.main_pair
  exact h1 ▸ hppt1
