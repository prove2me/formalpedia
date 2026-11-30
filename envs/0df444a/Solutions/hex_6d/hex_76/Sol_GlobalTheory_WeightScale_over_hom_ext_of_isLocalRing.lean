-- Prove2me | solution 1 for GlobalTheory.WeightScale.over_hom_ext_of_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:39.500099+00:00
-- url     : https://prove2.me/submissions/44d28d74-442b-4015-8872-db91246d731d

import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Theorems.hex_c6.hex_7e.Thm_GlobalTheory_WeightScale_ptHom_scaleMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_99.hex_22.Thm_GlobalTheory_hom_ext_of_localRing_points
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.WeightScale.ptHom_scaleMap

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
noncomputable section
open GlobalTheory GlobalTheory.WeightScale
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {u : R} (hu : IsUnit u)
  (hW : curve u W = W)
omit hu hW
namespace GlobalTheory.WeightScale
theorem _root_.solution {T Y : Over (Spec (.of R))} {f g : T ⟶ Y}
    (h : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra R A] (x : specOver R A ⟶ T),
      x ≫ f = x ≫ g) : f = g := by
  refine Over.OverMorphism.ext (hom_ext_of_localRing_points _ _ _ _ fun A _ _ t => ?_)
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective (t ≫ T.hom)
  let : Algebra R A := ρ.hom.toAlgebra
  exact congrArg (·.left) (h A (Over.homMk t hρ.symm))
end GlobalTheory.WeightScale
