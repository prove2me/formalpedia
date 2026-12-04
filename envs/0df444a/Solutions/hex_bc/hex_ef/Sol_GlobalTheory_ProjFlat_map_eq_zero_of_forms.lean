-- Prove2me | solution 1 for GlobalTheory.ProjFlat.map_eq_zero_of_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:38:39.479093+00:00
-- url     : https://prove2.me/submissions/e0ccdd38-c169-4c33-94d1-2bd02e05b181

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] {r : σ → A} {i : σ}
  {I : Ideal (MvPolynomial σ R)}
namespace GlobalTheory.ProjFlat
theorem _root_.solution {B : Type} [CommRing B] (θ : MvPolynomial σ R →+* B)
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I)
    (H : ∀ t F, F.IsHomogeneous t → F ∈ I → θ F = 0) {F : MvPolynomial σ R} (hF : F ∈ I) : θ F = 0 := by
  rw [← sum_homogeneousComponent F, map_sum]
  exact Finset.sum_eq_zero fun t _ => H t _ (homogeneousComponent_isHomogeneous t F) (hI F hF t)
end GlobalTheory.ProjFlat
