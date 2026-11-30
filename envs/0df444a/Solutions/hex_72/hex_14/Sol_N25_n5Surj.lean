-- Prove2me | solution 1 for N25.n5Surj
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:46:02.314012+00:00
-- url     : https://prove2.me/submissions/fb0b9f3f-140b-40be-a9e6-77ef736ec3e1

import Mathlib
import Definitions.hex_20.hex_d4.Def_N25_LocalFiveCondition
import Theorems.hex_07.hex_c9.Thm_N25_exists_ratPointModel
import Definitions.hex_63.hex_26.Def_N25_RatPointModel
import Theorems.hex_97.hex_c4.Thm_N25_RatPointModel_exists_localRealization
import Definitions.hex_72.hex_d3.Def_N25_LocalCarrier
import Theorems.hex_63.hex_de.Thm_AlgebraicGeometry_Scheme_exists_specMap_fixedField_comp_eq_of_forall_comp_eq
import Theorems.hex_85.hex_6d.Thm_N25_RatPointModel_localRealization_saturated
import Theorems.hex_8d.hex_4b.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul
import Theorems.hex_1d.hex_1d.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import Theorems.hex_8e.hex_a9.Thm_AlgebraicGeometry_existsUnique_section_comp_eq_of_isFinite_of_isAlgClosed
import Theorems.hex_e5.hex_38.Thm_N25_LocalFive_exists_finite_quotient_surjective_71_nsmul
import Definitions.hex_54.hex_95.Def_N25_LocalFiveIntegralPoints
import Definitions.hex_65.hex_80.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
import Definitions.hex_13.hex_92.Def_N25_LocalFiveArithmetic
import Theorems.hex_09.hex_5d.Thm_HenselianLocalRing_of_isAdicComplete_maximalIdeal
import Theorems.hex_a5.hex_12.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback
import Theorems.hex_5c.hex_11.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Theorems.hex_c1.hex_88.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_schemeHomOverComp_eq_and_nsmul_eq_of_henselianLocalRing
import Theorems.hex_1e.hex_60.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
import Theorems.hex_f3.hex_23.Thm_N25_LocalFive_finite_quotient_and_surjective_nsmul_comap

set_option autoImplicit false

noncomputable section

namespace N25

local instance instL_N25_n5Surj_bfd51b_s2ee859 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The literal local fixed subgroup inherits finite-index division by seventy-one
from the retained model through its saturated realization. -/
theorem _root_.solution : N5Surj := by
  obtain ⟨D⟩ := exists_ratPointModel
  obtain ⟨e, he, _, himage⟩ := D.exists_localRealization
  obtain ⟨U, hfin, hsurj⟩ :=
    LocalFive.exists_finite_quotient_surjective_71_nsmul D.G D.abelian D.comm
  exact ⟨U.comap e, LocalFive.finite_quotient_and_surjective_nsmul_comap e he 71
    (D.localRealization_saturated e himage) U hfin hsurj⟩

end N25
