-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.HolTPf.spherical_section_ne_zero_group
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:11:42.585559+00:00
-- url     : https://prove2.me/submissions/a0a2c560-0f26-440a-91ea-fc83c30a000d

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
import Theorems.hex_f2.hex_2c.Thm_PositivityTheory_Rg_Sw_AbsSt_det_mR_ne
import Theorems.hex_ea.hex_de.Thm_PositivityTheory_Rg_Sw_AbsSt_detU1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem solution (p q : ℕ) (e : ℤ) (y : GR n) : F0 p q e y ≠ 0 := by
  have h1 : (mR y).det ≠ 0 := PositivityTheory.Rg.Sw.AbsSt.det_mR_ne y
  obtain ⟨h2, h3⟩ := PositivityTheory.Rg.Sw.AbsSt.detU1 n y
  simp only [F0, f0]
  exact mul_ne_zero (zpow_ne_zero _ h1) (mul_ne_zero (zpow_ne_zero _ h2) (zpow_ne_zero _ h3))

