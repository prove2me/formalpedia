-- Prove2me | solution 1 for Formalism.DivisionValues.sectioned_dual_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:37:20.474627+00:00
-- url     : https://prove2.me/submissions/8798a241-cd83-4ca4-9965-ce377fdd9448

import Mathlib
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_a1.hex_4f.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_RatHerm
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_b9.hex_0e.Def_Lemmata_HermitianVanishing_KeyZero
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Theorems.hex_ac.hex_2c.Thm_Formalism_DivisionValues_exponent_index_lattice_dual_comap
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_2c.hex_6c.Thm_P2M_Formalism_DivisionValues_exponent_index_lattice_herm_entry__3ab095fa8450
import Theorems.hex_a3.hex_c1.Thm_Formalism_DivisionValues_exponent_index_lattice_herm_cut
import Theorems.hex_75.hex_6f.Thm_Formalism_DivisionValues_exponent_index_lattice_E_inj
import Theorems.hex_66.hex_dd.Thm_Formalism_DivisionValues_exponent_index_lattice_Pr_surj
import Theorems.hex_ec.hex_f5.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_isSymm
import Theorems.hex_06.hex_22.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_nondeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open exponent_index_lattice RationalHermitianForm
namespace Formalism.DivisionValues
theorem _root_.solution : CutDualLat := by
  intro K _ _ _ n d H hH hdet E Pr hO A hA
  have hs := hform_isSymm H (herm_entry' hH)
  exact dual_comap (hform H) hs (hform_nondeg H hs hdet.ne_zero) (hform (Eᴴ * H * E))
    (hform_isSymm _ (herm_entry' (herm_cut hH E))) hstar (Matrix.mulVecLin E) (Matrix.mulVecLin Pr)
    (adj hH hO) (E_inj hO) (Pr_surj hO) A hA
end Formalism.DivisionValues
