-- Prove2me | solution 1 for GlobalTheory.DedekindExt.exists_fromSpecStalk_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:29.655857+00:00
-- url     : https://prove2.me/submissions/0a1d46ad-d317-4ba4-bd71-00e5ac732cb1

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_DedekindExt_exists_spec_factor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (M : Submonoid R)
    [IsLocalization M T] (s : PrimeSpectrum R) (hM : M ≤ s.asIdeal.primeCompl) :
    ∃ a : Spec ((Sp R).presheaf.stalk s) ⟶ Sp T, a ≫ spMap (algebraMap R T) = (Sp R).fromSpecStalk s := by
  have hu : ∀ y : M, IsUnit ((StructureSheaf.toStalk R s).hom y) := fun y =>
    IsLocalization.map_units ((Spec.structureSheaf R).presheaf.stalk s) (⟨y.1, hM y.2⟩ : s.asIdeal.primeCompl)
  obtain ⟨a, ha⟩ := exists_spec_factor R T M (StructureSheaf.toStalk R s) hu
  exact ⟨a, ha.trans (Spec.fromSpecStalk_eq' (CommRingCat.of R) s).symm⟩
end GlobalTheory.DedekindExt
