-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalCuspWidthNat_dvd_of_level_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:30:56.395669+00:00
-- url     : https://prove2.me/submissions/74f0212e-9089-4c0b-a6c0-49ee1891e5eb

import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
import Definitions.hex_80.hex_2c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLevelCuspArithmetic
import Theorems.hex_45.hex_84.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspWidth_dvd_of_positive_zmultiple
import Theorems.hex_a0.hex_5c.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspGroup_level_le
import Theorems.hex_f3.hex_8a.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspGroup_periods_generated
import Theorems.hex_ce.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspWidthNat_cast
import Theorems.hex_e6.hex_92.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspWidthNat_positive


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular Pointwise
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N M : ℕ) [NeZero N] [NeZero M]
    (hNM : N ∣ M) (ρ : SL(2, ℤ)) :
    lpsOriginalCuspWidthNat N ρ ∣ lpsOriginalCuspWidthNat M ρ := by
  have hp := Subgroup.strictWidthInfty_mem_strictPeriods (lpsOriginalCuspGroup M ρ)
  have hg := Subgroup.mem_strictPeriods_iff.mp hp
  have hn := Subgroup.mem_strictPeriods_iff.mpr (lpsOriginalCuspGroup_level_le N M hNM ρ hg)
  rw [lpsOriginalCuspGroup_periods_generated] at hn
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hn
  rw [lpsOriginalCuspWidthNat_cast, lpsOriginalCuspWidthNat_cast] at hz
  exact lpsOriginalCuspWidth_dvd_of_positive_zmultiple _ _
    (lpsOriginalCuspWidthNat_positive N ρ) (lpsOriginalCuspWidthNat_positive M ρ) z hz
end QEC.Coding.TannerLiftedProduct
