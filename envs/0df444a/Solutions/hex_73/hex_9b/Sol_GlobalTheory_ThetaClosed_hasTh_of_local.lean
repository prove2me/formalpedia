-- Prove2me | solution 1 for GlobalTheory.ThetaClosed.hasTh_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:58.547474+00:00
-- url     : https://prove2.me/submissions/280fe36d-c232-49ae-a3d6-c00820073f4a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_9f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBaseStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Theorems.hex_4e.hex_a9.Thm_GlobalTheory_ThetaClosed_isThetaPt_of_local
import Theorems.hex_5b.hex_dc.Thm_GlobalTheory_ThetaClosed_lab_pow
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
  (t : TObj g (N' ^ 2) J b s)
namespace GlobalTheory.ThetaClosed
theorem _root_.solution (ho : Odd N') {R : Type} [CommRing R] {x : Sp R ⟶ S} {v : Ix g (N' ^ 2) → R}
    (H : ∀ q : Ideal R, q.IsPrime → ∃ f ∉ q, t.HasTh (spMap (algebraMap R (Localization.Away f)) ≫ x)
      (fun a => algebraMap R (Localization.Away f) (v a))) : t.HasTh x v := by
  refine isThetaPt_of_local t.pol ho ?_ (fun a => ?_) fun p => ?_
  · have h := (b.unit.map (Scheme.ΓSpecIso (CommRingCat.of o)).inv.hom).map (x ≫ s).appTop.hom
    rw [map_natCast, map_natCast, Nat.cast_pow] at h
    exact (isUnit_pow_iff two_ne_zero).1 h
  · exact (MonObj.comp_pow _ _ _).symm.trans ((congrArg (_ ≫ ·) (lab_pow t a)).trans (MonObj.comp_one _))
  obtain ⟨f, hf, H⟩ := H (show PrimeSpectrum R from p).asIdeal inferInstance
  refine ⟨Over.mk (spMap (algebraMap R (Localization.Away f)) ≫ x),
    Over.homMk (spMap (algebraMap R (Localization.Away f))) rfl,
    inferInstanceAs (IsOpenImmersion (spMap (algebraMap R (Localization.Away f)))), ?_, ?_⟩
  · have := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
    exact this.ge hf
  · unfold TObj.HasTh at H
    convert H using 2 with a a
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.OverMorphism.ext rfl))
    · exact (congrArg (fun q => q.hom (v a))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (Localization.Away f))))).symm
end GlobalTheory.ThetaClosed
