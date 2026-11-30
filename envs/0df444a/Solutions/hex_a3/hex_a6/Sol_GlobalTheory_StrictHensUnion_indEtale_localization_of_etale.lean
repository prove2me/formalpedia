-- Prove2me | solution 1 for GlobalTheory.StrictHensUnion.indEtale_localization_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:24.73811+00:00
-- url     : https://prove2.me/submissions/850d0100-45d1-4879-8743-c855a055e736

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Theorems.hex_e0.hex_a0.Thm_GlobalTheory_StrictHensUnion_DivIdx_el_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion
open CategoryTheory Limits
namespace GlobalTheory.StrictHensUnion
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] (M : Submonoid A), GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R (Localization M)) := by
  intro R A _ _ _ _ M
  haveI : IsFiltered (DivIdx M) := inferInstance
  have hunit : ∀ {x y : DivIdx M}, x ≤ y →
      IsUnit (algebraMap A (Localization.Away y.el) x.el) := by
    intro x y h
    obtain ⟨c, hc⟩ := h
    have hy := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y.el) y.el
    have he : algebraMap A (Localization.Away y.el) y.el =
        algebraMap A (Localization.Away y.el) x.el * algebraMap A (Localization.Away y.el) c := by
      rw [← map_mul, ← hc]
    exact isUnit_of_mul_isUnit_left (he ▸ hy)
  have hM : ∀ x : DivIdx M, IsUnit (algebraMap A (Localization M) x.el) :=
    fun x => IsLocalization.map_units (Localization M) (⟨x.el, x.el_mem⟩ : M)
  let F : DivIdx M ⥤ CommRingCat.{0} :=
    { obj := fun x => CommRingCat.of (Localization.Away x.el)
      map := fun {x y} h => CommRingCat.ofHom (IsLocalization.Away.lift x.el (hunit (leOfHom h)))
      map_id := fun x => by
        ext1
        apply IsLocalization.ringHom_ext (Submonoid.powers x.el)
        ext a
        simp [IsLocalization.Away.lift_comp]
      map_comp := fun {x y z} f g => by
        ext1
        apply IsLocalization.ringHom_ext (Submonoid.powers x.el)
        ext a
        simp [IsLocalization.Away.lift, IsLocalization.lift_eq] }
  let t : (Functor.const (DivIdx M)).obj (CommRingCat.of R) ⟶ F :=
    { app := fun x => CommRingCat.ofHom (algebraMap R (Localization.Away x.el))
      naturality := fun x y h => by
        ext r
        simp [F, IsScalarTower.algebraMap_apply R A (Localization.Away x.el),
          IsScalarTower.algebraMap_apply R A (Localization.Away y.el),
          IsLocalization.Away.lift, IsLocalization.lift_eq] }
  let s : F ⟶ (Functor.const (DivIdx M)).obj (CommRingCat.of (Localization M)) :=
    { app := fun x => CommRingCat.ofHom (IsLocalization.Away.lift x.el (hM x))
      naturality := fun x y h => by
        ext1
        apply IsLocalization.ringHom_ext (Submonoid.powers x.el)
        ext a
        simp [F, IsLocalization.Away.lift, IsLocalization.lift_eq] }
  refine ⟨DivIdx M, inferInstance, inferInstance, F, t, s, ?_, fun x => ⟨?_, ?_⟩⟩
  · haveI : ReflectsColimit F (forget CommRingCat.{0}) :=
      reflectsColimit_of_reflectsIsomorphisms _ _
    refine isColimitOfReflects (forget CommRingCat.{0}) ?_
    refine Types.FilteredColimit.isColimitOf' _ _ (fun z => ?_) (fun x u v huv => ?_)
    · obtain ⟨⟨a, m⟩, hz⟩ := IsLocalization.mk'_surjective M (show Localization M from z)
      let mi : DivIdx M := (show DivIdx M from m)
      have hmi : mi.el = (m : A) := rfl
      refine ⟨mi, (algebraMap A (Localization.Away mi.el) a *
        IsLocalization.Away.invSelf (S := Localization.Away mi.el) mi.el : Localization.Away mi.el), ?_⟩
      change (show Localization M from z) = IsLocalization.Away.lift mi.el (hM mi)
        (algebraMap A (Localization.Away mi.el) a * IsLocalization.Away.invSelf mi.el)
      have h1 : ∀ b : A, IsLocalization.Away.lift mi.el (hM mi)
          (algebraMap A (Localization.Away mi.el) b) = algebraMap A (Localization M) b := by
        intro b
        simp [IsLocalization.Away.lift, IsLocalization.lift_eq]
      rw [← hz, IsLocalization.mk'_eq_iff_eq_mul, ← hmi, ← h1 mi.el, ← h1 a, ← map_mul, mul_assoc,
        mul_comm (IsLocalization.Away.invSelf mi.el), IsLocalization.Away.mul_invSelf, mul_one]
    · let u' : Localization.Away x.el := u
      let v' : Localization.Away x.el := v
      let φx : Localization.Away x.el →+* Localization M := IsLocalization.Away.lift x.el (hM x)
      have huv' : φx (u' - v') = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 huv
      obtain ⟨⟨a, p⟩, hw0⟩ := IsLocalization.mk'_surjective (Submonoid.powers x.el) (u' - v')
      have hw : IsLocalization.mk' (Localization.Away x.el) a p = u' - v' := hw0
      have ha : algebraMap A (Localization M) a = 0 := by
        have h2 := IsLocalization.mk'_spec (Localization.Away x.el) a p
        have h3 := congrArg φx h2
        rw [map_mul, hw, huv', zero_mul] at h3
        rw [h3]
        simp [φx, IsLocalization.Away.lift, IsLocalization.lift_eq]
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M (Localization M) a).1 ha
      let k : DivIdx M := (show DivIdx M from ((show M from x) * m))
      have hk : k.el = x.el * (m : A) := rfl
      have hxk : x ≤ k := ⟨(m : A), hk⟩
      refine ⟨k, homOfLE hxk, ?_⟩
      change IsLocalization.Away.lift x.el (hunit hxk) u' = IsLocalization.Away.lift x.el (hunit hxk) v'
      rw [← sub_eq_zero, ← map_sub, ← hw]
      have hmk : IsUnit (algebraMap A (Localization.Away k.el) (m : A)) := by
        have hy := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away k.el) k.el
        rw [hk, map_mul] at hy
        exact isUnit_of_mul_isUnit_right hy
      have hak : algebraMap A (Localization.Away k.el) a = 0 := by
        apply (hmk.mul_right_eq_zero).1
        rw [← map_mul, hm, map_zero]
      have hpk : IsUnit (IsLocalization.Away.lift x.el (hunit hxk)
          (algebraMap A (Localization.Away x.el) (p : A))) := by
        obtain ⟨n, hn⟩ := p.2
        rw [← hn, map_pow, map_pow]
        exact ((IsLocalization.Away.algebraMap_isUnit x.el).map _).pow n
      apply (hpk.mul_left_eq_zero).1
      rw [← map_mul, IsLocalization.mk'_spec]
      simp [IsLocalization.Away.lift, IsLocalization.lift_eq, hak]
  · haveI : Algebra.Etale A (Localization.Away x.el) :=
      Algebra.Etale.of_isLocalizationAway x.el
    haveI : Algebra.Etale R (Localization.Away x.el) :=
      Algebra.Etale.comp R A _
    change RingHom.Etale (algebraMap R (Localization.Away x.el))
    exact RingHom.etale_algebraMap.2 inferInstance
  · ext r
    simp [t, s, IsScalarTower.algebraMap_apply R A (Localization.Away x.el),
      IsScalarTower.algebraMap_apply R A (Localization M), IsLocalization.Away.lift]
    exact IsLocalization.lift_eq _ _
end GlobalTheory.StrictHensUnion
