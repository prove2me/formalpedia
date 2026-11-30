-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.basicOpen_chartHom_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:59:52.3741+00:00
-- url     : https://prove2.me/submissions/d564b814-bbac-435b-8b67-5da8a87d868e

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Theorems.hex_40.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_basicOpen_awayToSection_isLocalizationElem
import Theorems.hex_58.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chartHom_X
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (i j : Fin (n + 1)) :
    (projectiveSpace A n).basicOpen (chartHom i (X j : MvPolynomial (Fin (n + 1)) A)) =
      Proj.basicOpen (grading A n) (X i) ⊓ Proj.basicOpen (grading A n) (X j) := by
  rw [chartHom_X]
  exact ProjHom.basicOpen_awayToSection_isLocalizationElem _ (X_mem i) one_pos (X_mem j) one_pos
end GroundTheory.Arith.SchemeCoh.ProjSpace
