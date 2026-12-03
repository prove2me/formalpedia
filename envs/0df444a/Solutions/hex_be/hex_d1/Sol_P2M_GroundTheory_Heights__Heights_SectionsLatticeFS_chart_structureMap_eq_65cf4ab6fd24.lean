-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_chart_structureMap_eq_65cf4ab6fd24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:51.383287+00:00
-- url     : https://prove2.me/submissions/c92c02f3-2622-4b0c-9e81-d9f99007f107

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_ae.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory GroundTheory.Arith.SchemeCoh MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
theorem _root_.solution (A : Type u) [CommRing A] (N : ℕ) (j : Fin (N + 1)) :
    (HomogeneousLocalization.fromZeroRingHom (ProjSpace.grading A N)
        (Submonoid.powers (X j : MvPolynomial (Fin (N + 1)) A))).comp
        (algebraMap A (ProjSpace.grading A N 0)) =
      (ProjSpace.polyToChart A j).comp C := by
  rw [ProjSpace.polyToChart, MvPolynomial.eval₂Hom_comp_C]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
