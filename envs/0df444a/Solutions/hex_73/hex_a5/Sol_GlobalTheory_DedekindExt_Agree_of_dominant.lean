-- Prove2me | solution 1 for GlobalTheory.DedekindExt.Agree.of_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:37:12.196274+00:00
-- url     : https://prove2.me/submissions/b8ba11ff-d482-44be-b377-50d1d6bdce3f

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_ExtUnique_hom_ext_of_dominant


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
namespace Agree
theorem _root_.solution {φ : X' ⟶ X} [Flat φ] {f : X' ⟶ Y} (sX : X ⟶ S) (sY : Y ⟶ S) [IsSeparated sY]
    (hf : f ≫ sY = φ ≫ sX) {W W' : Scheme.{0}} {i : W ⟶ X} {g : W ⟶ Y} (hg : g ≫ sY = i ≫ sX)
    (c : W' ⟶ W) [QuasiCompact c] [IsSchemeTheoreticallyDominant c] (h : Agree φ f (c ≫ i) (c ≫ g)) :
    Agree φ f i g := by
  have key : pullback.fst i φ ≫ g = pullback.snd i φ ≫ f := by
    have : IsSchemeTheoreticallyDominant (pullback.snd c (pullback.fst i φ)) :=
      .of_isPullback (IsPullback.of_hasPullback c (pullback.fst i φ))
    refine ExtUnique.hom_ext_of_dominant sY ?_ (pullback.snd c (pullback.fst i φ)) ?_
    · rw [Category.assoc, Category.assoc, hg, hf, pullback.condition_assoc]
    · rw [← pullback.condition_assoc, ← Category.assoc (pullback.snd _ _)]
      refine h _ _ _ ?_
      rw [pullback.condition_assoc, Category.assoc, pullback.condition]
  intro T u u' e
  rw [← pullback.lift_fst u u' e, Category.assoc, key, pullback.lift_snd_assoc]
end Agree
end GlobalTheory.DedekindExt
