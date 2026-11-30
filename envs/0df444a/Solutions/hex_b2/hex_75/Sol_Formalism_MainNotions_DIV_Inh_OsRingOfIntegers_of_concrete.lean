-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.OsRingOfIntegers_of_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:06:26.761726+00:00
-- url     : https://prove2.me/submissions/dd6c9496-7c4f-45f1-acef-6e01fbb0ee7a

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (h : OsConcrete D) : OsRingOfIntegers D := by
  obtain ⟨hinj, K, hK⟩ := h
  letI : NumberField D.what₂.LL := D.nfLL
  haveI : FiniteDimensional ℚ K := inferInstance
  haveI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let g : 𝓞 K →+* D.what₂.LL := (algebraMap K D.what₂.LL).comp (algebraMap (𝓞 K) K)
  have hg : Function.Injective g :=
    (algebraMap K D.what₂.LL).injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hrange : g.range = D.what₂.OtoLL.range := by
    ext y
    rw [RingHom.mem_range, RingHom.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      have hy : g a ∈ Set.range D.what₂.OtoLL := by
        rw [hK, Set.mem_setOf_eq]
        exact ⟨(algebraMap (𝓞 K) K a).2,
          IsIntegral.algebraMap (R := ℤ) (A := K) (B := D.what₂.LL)
            ((IsIntegralClosure.isIntegral_iff (A := 𝓞 K) (R := ℤ) (B := K)).mpr ⟨a, rfl⟩)⟩
      exact hy
    · rintro ⟨x, rfl⟩
      have hx : D.what₂.OtoLL x ∈ Set.range D.what₂.OtoLL := ⟨x, rfl⟩
      rw [hK, Set.mem_setOf_eq] at hx
      obtain ⟨hxK, hxI⟩ := hx
      have hz : IsIntegral ℤ (⟨D.what₂.OtoLL x, hxK⟩ : K) :=
        (isIntegral_algebraMap_iff (algebraMap K D.what₂.LL).injective).mp hxI
      obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K) (R := ℤ) (B := K)).mp hz
      refine ⟨a, ?_⟩
      show algebraMap K D.what₂.LL (algebraMap (𝓞 K) K a) = _
      rw [ha]
      rfl
  exact ⟨K, inferInstance, inferInstance, ⟨(RingEquiv.ofBijective g.rangeRestrict
    ⟨fun a b hab => hg (by have h := congrArg Subtype.val hab; exact h), g.rangeRestrict_surjective⟩).trans
    ((RingEquiv.subringCongr hrange).trans (RingEquiv.ofBijective D.what₂.OtoLL.rangeRestrict
      ⟨fun a b hab => hinj (by have h := congrArg Subtype.val hab; exact h), D.what₂.OtoLL.rangeRestrict_surjective⟩).symm)⟩⟩
end Formalism.MainNotions.DIV.Inh
