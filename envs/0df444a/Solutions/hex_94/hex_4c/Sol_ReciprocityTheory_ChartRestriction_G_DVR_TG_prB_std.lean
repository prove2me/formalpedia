-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.prB_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:10:50.745845+00:00
-- url     : https://prove2.me/submissions/50ae1ded-e724-41d9-8e96-ca6f912da3ab

import Definitions.hex_1f.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenRank
import Definitions.hex_e3.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenVal
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK
import Definitions.hex_6b.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenTerms
import Theorems.hex_5c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_flat_B
import Theorems.hex_c4.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_isDominant_jF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (D)
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution : IsSchemeTheoreticallyDominant (DegPre.prB D.toPre (FractionRing R)).left ∧
    QuasiCompact (DegPre.prB D.toPre (FractionRing R)).left := by
  have := flat_B (D := D)
  have := isDominant_jF R
  have : IsSchemeTheoreticallyDominant (jF R) := IsSchemeTheoreticallyDominant.of_isDominant _
  have : IsIso (jFK (R := R) (FractionRing R)) := by
    have : IsIso (CommRingCat.ofHom (algebraMap (FractionRing R) (FractionRing R))) := by
      rw [Algebra.algebraMap_self]
      exact inferInstanceAs (IsIso (𝟙 (CommRingCat.of (FractionRing R))))
    infer_instance
  have : IsSchemeTheoreticallyDominant (TF (R := R) (FractionRing R)).hom :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (jFK (R := R) (FractionRing R) ≫ jF R))
  have : QuasiCompact (TF (R := R) (FractionRing R)).hom :=
    inferInstanceAs (QuasiCompact (jFK (R := R) (FractionRing R) ≫ jF R))
  exact ⟨inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.snd _ _)),
    inferInstanceAs (QuasiCompact (pullback.snd _ _))⟩
end ReciprocityTheory.ChartRestriction.G.DVR.TG
