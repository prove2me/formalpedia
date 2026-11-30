-- Prove2me | solution 1 for Nikodym.LowerBound.span_image_algebraMap_fractionRing_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:04.278218+00:00
-- url     : https://prove2.me/submissions/714acef5-b7fc-437e-820a-48b0e3f21674

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution {T : Set R} (hT : T.Finite)
    (hspan : Submodule.span S T = ⊤) :
    Submodule.span (FractionRing S) (algebraMap R (FractionRing R) '' T) = ⊤ := by
  set f : R →ₐ[S] FractionRing R := IsScalarTower.toAlgHom S R (FractionRing R) with hf
  set V := Submodule.span (FractionRing S) (algebraMap R (FractionRing R) '' T) with hV
  -- the image of `R` lies in `V`
  have hR : ∀ x : R, algebraMap R (FractionRing R) x ∈ V := by
    intro x
    have hx : x ∈ Submodule.span S T := hspan ▸ Submodule.mem_top
    have h1 : f.toLinearMap x ∈ (Submodule.span S T).map f.toLinearMap :=
      Submodule.mem_map_of_mem hx
    rw [Submodule.map_span] at h1
    have h2 := Submodule.span_le_restrictScalars S (FractionRing S) (⇑f.toLinearMap '' T) h1
    rw [Submodule.restrictScalars_mem] at h2
    have himg : ⇑f.toLinearMap '' T = algebraMap R (FractionRing R) '' T := by
      congr 1
    rw [himg] at h2
    exact h2
  have h1 : (1 : FractionRing R) ∈ V := by simpa using hR 1
  have hmul : ∀ a b : FractionRing R, a ∈ V → b ∈ V → a * b ∈ V := by
    intro a b ha hb
    have hVV : V * V ≤ V := by
      rw [hV, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨u, -, rfl⟩, _, ⟨w, -, rfl⟩, rfl⟩
      change algebraMap R (FractionRing R) u * algebraMap R (FractionRing R) w ∈ V
      rw [← map_mul]
      exact hR _
    exact hVV (Submodule.mul_mem_mul ha hb)
  -- `V` as a subalgebra: finite-dimensional, a domain, hence a field
  set A : Subalgebra (FractionRing S) (FractionRing R) := V.toSubalgebra h1 hmul with hA
  haveI : Module.Finite (FractionRing S) A := by
    have : Module.Finite (FractionRing S) V :=
      Module.Finite.span_of_finite (FractionRing S) (hT.image _)
    refine Subalgebra.finiteDimensional_toSubmodule.mp ?_
    rw [hA, Submodule.toSubalgebra_toSubmodule]
    exact this
  haveI : Algebra.IsIntegral (FractionRing S) A := Algebra.IsIntegral.of_finite _ _
  have hinjA : Function.Injective (algebraMap (FractionRing S) A) := by
    intro a b hab
    have := congrArg Subtype.val hab
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap] at this
    exact (algebraMap (FractionRing S) (FractionRing R)).injective this
  have hfield : IsField A :=
    (Algebra.IsIntegral.isField_iff_isField hinjA).mp (Field.toIsField (FractionRing S))
  -- inverses of nonzero elements of `R` lie in `V`
  have hinv : ∀ x : R, x ≠ 0 → (algebraMap R (FractionRing R) x)⁻¹ ∈ V := by
    intro x hx
    have hxA : (⟨algebraMap R (FractionRing R) x, hR x⟩ : A) ≠ 0 := by
      intro h
      apply hx
      have h' := congrArg Subtype.val h
      exact (map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mp h'
    obtain ⟨w, hw⟩ := hfield.mul_inv_cancel hxA
    have hw' : algebraMap R (FractionRing R) x * (w : FractionRing R) = 1 := congrArg Subtype.val hw
    rw [← eq_inv_of_mul_eq_one_right hw']
    exact w.2
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
  rw [div_eq_mul_inv]
  exact hmul _ _ (hR a) (hinv b (nonZeroDivisors.ne_zero hb))
end Nikodym.LowerBound
