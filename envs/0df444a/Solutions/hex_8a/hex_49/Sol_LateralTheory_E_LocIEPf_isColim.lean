-- Prove2me | solution 1 for LateralTheory.E.LocIEPf.isColim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:41:27.177083+00:00
-- url     : https://prove2.me/submissions/8f267e96-eb4c-4641-b9fd-7d49915d7fea

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Definitions.hex_71.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LocIEPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LocIEPf
variable {A : Type} [CommRing A]
variable (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]
namespace LateralTheory.E.LocIEPf
theorem _root_.solution : Nonempty (IsColimit (Cocone.mk _ (sN S B))) := by
  have : ReflectsColimitsOfShape (DivS S) (forget CommRingCat.{0}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget CommRingCat.{0}) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
  · intro (x : B)
    obtain ⟨⟨a, m⟩, hx⟩ := IsLocalization.surj S x
    let s : DivS S := mkD (m : A) m.2
    refine ⟨s, IsLocalization.mk' (Localization.Away (val s)) a
      (⟨val s, Submonoid.mem_powers _⟩ : Submonoid.powers (val s)), ?_⟩
    change x = lB S B s _
    have hu := IsLocalization.map_units B m
    refine hu.mul_right_cancel ?_
    rw [hx]
    have h2 : algebraMap A B (m : A) = lB S B s (algebraMap A _ (val s)) := by rw [lB_alg]; rfl
    rw [h2, ← map_mul, IsLocalization.mk'_spec, lB_alg]
  · intro i (y : Localization.Away (val i)) (y' : Localization.Away (val i)) h
    change lB S B i y = lB S B i y' at h
    obtain ⟨⟨c, m⟩, hd⟩ := IsLocalization.surj (Submonoid.powers (val i)) (y - y')
    have hc : algebraMap A B c = algebraMap A B 0 := by
      have := congrArg (lB S B i) hd
      rw [map_mul, map_sub, h, sub_self, zero_mul, lB_alg] at this
      rw [map_zero]; exact this.symm
    obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := S) hc
    let k : DivS S := mkD (val i * (u : A)) (S.mul_mem (val_mem i) u.2)
    have hik : val i ∣ val k := Dvd.intro _ rfl
    refine ⟨k, homOfLE hik, ?_⟩
    change mp hik y = mp hik y'
    rw [← sub_eq_zero, ← map_sub]
    have hm : IsUnit (algebraMap A (Localization.Away (val k)) (m : A)) := by
      obtain ⟨n, hn⟩ := m.2
      rw [← hn, map_pow]; exact (unit_of_dvd hik).pow n
    have hck : algebraMap A (Localization.Away (val k)) c = 0 := by
      have hu' : IsUnit (algebraMap A (Localization.Away (val k)) (u : A)) :=
        unit_of_dvd (Dvd.intro_left _ rfl)
      have := congrArg (algebraMap A (Localization.Away (val k))) hu
      rw [mul_zero, map_mul, map_zero] at this
      exact (hu'.mul_right_eq_zero).1 this
    refine (hm.mul_left_eq_zero).1 ?_
    rw [← mp_alg hik, ← map_mul, hd, mp_alg, hck]
end LateralTheory.E.LocIEPf
