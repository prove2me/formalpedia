-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exceptionalQuotientEquiv_mk_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:55:47.932728+00:00
-- url     : https://prove2.me/submissions/7b6b03b8-9198-4e66-b636-4ca0a08b323c

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_33.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalDivisorChart
import Theorems.hex_eb.hex_a0.Thm_FunctorialResolution_EmbeddedResolution_exceptionalQuotientEquivMvPolynomial_mk_appLE
import Theorems.hex_d9.hex_83.Thm_FunctorialResolution_EmbeddedResolution_isPullback_blowupChart_of_isBlowupAlongIdealSheaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (hZ : restrictIdeal Z U = c.coordIdeal S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    exceptionalQuotientEquivOfIsBlowup hU hπ hZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(blowupChartOfIsBlowup π c S hπ hZ s hs).chart.coord s}))
          ((π.appLE U (blowupChartOfIsBlowup π c S hπ hZ s hs).domain
            (blowupChartOfIsBlowup π c S hπ hZ s hs).domain_le).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  exceptionalQuotientEquivMvPolynomial_mk_appLE hU Z hZ (blowupChartOfIsBlowup π c S hπ hZ s hs) hs
    (isPullback_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZ s hs) a
end FunctorialResolution.EmbeddedResolution
