-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.HasDeg.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:18.753972+00:00
-- url     : https://prove2.me/submissions/98fbd381-9030-45fa-9f88-def021feab12

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_63.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_finite_support
import Theorems.hex_60.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_valAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
attribute [instance] FibreCurve.fk FibreCurve.fκ FibreCurve.alg
open GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
open ProjectiveLinePlaces
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ϖ : Ω} (Γ : FibreCurve ξ ϖ) {L L' M : Lat ξ Ω} {d d' : ℤ}
variable {Γ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
namespace HasDeg
theorem _root_.solution (hM : ∀ p e e', L.IsGenAt p e → L'.IsGenAt p e' → M.IsGenAt p (e * e'))
    (h : Γ.HasDeg L d) (h' : Γ.HasDeg L' d') : Γ.HasDeg M (d + d') := by
  obtain ⟨e, f, r, he, hf, hr, hfin, hd⟩ := h
  obtain ⟨e', f', r', he', hf', hr', hfin', hd'⟩ := h'
  refine ⟨e * e', fun i => f i * f' i, fun i => r i * r' i, hM _ _ _ he he', fun i => ?_, fun i => ⟨?_, ?_⟩,
    (hfin.union hfin').subset fun i hi => ?_, ?_⟩
  · obtain ⟨h, hi⟩ := hf i
    obtain ⟨_, hi'⟩ := hf' i
    exact ⟨h, hM _ _ _ hi hi'⟩
  · exact mul_ne_zero (hr i).1 (hr' i).1
  · rw [mul_div_mul_comm]
    exact CoordModel.valAt_mul (hr i).2 (hr' i).2
  · by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hi (by rw [map_mul, hc.1, hc.2, mul_one])
  · have : ∀ i, WithZero.log (Γ.C.v i (r i * r' i)) =
        WithZero.log (Γ.C.v i (r i)) + WithZero.log (Γ.C.v i (r' i)) := fun i => by
      rw [map_mul, WithZero.log_mul (by simpa using (hr i).1) (by simpa using (hr' i).1)]
    simp_rw [this, neg_add, mul_add]
    rw [finsum_add_distrib (Γ.finite_support hfin) (Γ.finite_support hfin'), hd, hd']
end HasDeg
end GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
