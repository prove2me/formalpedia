-- Prove2me | solution 1 for GlobalTheory.DedekindExt.exists_of_stalks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:19.452648+00:00
-- url     : https://prove2.me/submissions/f2624d54-e52b-4192-af8c-5921c98d9a76

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_25.hex_87.Thm_GlobalTheory_DedekindExt_exists_open_agree
import Theorems.hex_48.hex_f7.Thm_GlobalTheory_DedekindExt_exists_of_locally
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.DedekindExt
variable {X X' Y S : Scheme.{0}}
namespace GlobalTheory.DedekindExt
theorem _root_.solution [IsLocallyNoetherian X] {U : Scheme.{0}} {j : U ⟶ S} [QuasiCompact j] [Flat j]
    [IsSchemeTheoreticallyDominant j]
    {φ : X' ⟶ X} {p : X' ⟶ U} {f : X' ⟶ Y} (sX : X ⟶ S) [Flat sX] (sY : Y ⟶ S) [IsSeparated sY]
    [LocallyOfFiniteType sY] (hp : IsPullback φ p sX j) (hf : f ≫ sY = φ ≫ sX)
    (h : ∀ s : S, ∃ (T : Scheme.{0}) (t : T ⟶ S) (a : Spec (S.presheaf.stalk s) ⟶ T) (g : pullback sX t ⟶ Y),
      a ≫ t = S.fromSpecStalk s ∧ g ≫ sY = pullback.fst sX t ≫ sX ∧ Agree φ f (pullback.fst sX t) g) :
    ∃ F : X ⟶ Y, F ≫ sY = sX ∧ φ ≫ F = f := by
  have : Flat φ := MorphismProperty.of_isPullback hp.flip ‹_›
  refine exists_of_locally sX sY hp fun x => ?_
  obtain ⟨T, t, a, g, ha, hg, hA⟩ := h (sX x)
  have e : X.fromSpecStalk x ≫ sX = (Spec.map (sX.stalkMap x) ≫ a) ≫ t := by
    rw [Category.assoc, ha, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have h₁ := hA.comp (pullback.lift _ _ e)
  rw [pullback.lift_fst] at h₁
  exact exists_open_agree sX sY hf x _ (by rw [Category.assoc, hg, pullback.lift_fst_assoc]) h₁
end GlobalTheory.DedekindExt
