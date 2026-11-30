-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.inChart_of_goodChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:44.193246+00:00
-- url     : https://prove2.me/submissions/0eeb17ca-55f4-4da1-80b3-0ee9e74583d7

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Theorems.hex_cc.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_inj
import Theorems.hex_bb.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_exists_gm
import Theorems.hex_ca.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_mem_regAt_of_gm
import Theorems.hex_af.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_val_specializes
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_specializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
    (hT : CoordTie ℤ ξ x) {C : Type} [Field C] (V : ValuationSubring C)
    (z : Spec (CommRingCat.of V) ⟶ X) (hz : genPt ξ ⤳ centre z)
    (h : genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z)) {c : κ}
    (hg : GoodChart V ξ x (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) h c) :
    InChart ξ x c ⟨centre z, hz⟩ := by
  have w : centre (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) ⤳ centre z :=
    (IsLocalRing.specializes_closedPoint (R := V) _).map z.continuous
  obtain ⟨c', hc', hreg⟩ := hT.cover ⟨centre z, hz⟩
  obtain ⟨hc, hj⟩ := hg
  obtain ⟨t, ht⟩ := exists_gm (hreg c)
  obtain ⟨u, hu, huV⟩ := hj c'
  have ht' := gm_specializes ξ h hz w t
  rw [ht] at ht'
  have hmul : (X.presheaf.stalkSpecializes w).hom t * u = 1 := by
    apply gm_inj hT.gen h
    rw [map_mul, map_one, ht', hu]
    field_simp
  have hv := val_specializes (CommRingCat.ofHom (algebraMap V C)) z w t
  have hvu : val z t * ⟨_, huV⟩ = 1 := by
    apply Subtype.ext
    have := congrArg (val (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z)) hmul
    rw [map_mul, map_one, hv] at this
    exact this
  have hunit : IsUnit t := isUnit_of_map_unit (val z) _ (IsUnit.of_mul_eq_one _ hvu)
  obtain ⟨e, rfl⟩ := hunit
  refine ⟨hc, fun j => ?_⟩
  obtain ⟨b, hb⟩ := exists_gm (hreg j)
  have h1 : gm ξ hz (↑e⁻¹ : X.presheaf.stalk (centre z)) * (x c / x c') = 1 := by
    rw [← ht, ← map_mul, Units.inv_mul, map_one]
  have h2 : gm ξ hz (↑e⁻¹ : X.presheaf.stalk (centre z)) = x c' / x c := by
    field_simp at h1 ⊢
    exact h1
  have h3 : x j / x c = gm ξ hz (b * (↑e⁻¹ : X.presheaf.stalk (centre z))) := by
    rw [map_mul, hb, h2]
    field_simp
  rw [h3]
  exact mem_regAt_of_gm _
end GlobalTheory.CompanionTheory.Ar.CoordExtend
