-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.subsingleton_etale_additive_one_of_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-11-28T07:17:12.035329+00:00
-- url     : https://prove2.me/submissions/12dfd2ef-e0c3-4b3b-a073-d7522341d5dd

import Definitions.hex_ca.hex_54.Def_AlgebraicGeometry_EtaleAdditiveStructureSheaf
import Theorems.hex_f6.hex_e4.Thm_AlgebraicGeometry_Scheme_subsingleton_smallEtale_additive_succ_of_isAffine

noncomputable section

section

section

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (X : Scheme.{u}) [IsAffine X] :
    Subsingleton ((PhilipponEtaleAdditiveStructureSheaf.sheaf X).H 1) := by
  exact AlgebraicGeometry.Scheme.subsingleton_smallEtale_additive_succ_of_isAffine X 0

end

end
