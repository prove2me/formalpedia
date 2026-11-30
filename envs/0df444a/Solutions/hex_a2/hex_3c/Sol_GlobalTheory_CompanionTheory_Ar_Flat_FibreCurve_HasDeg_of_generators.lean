-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.HasDeg.of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:49:22.899696+00:00
-- url     : https://prove2.me/submissions/c21ac212-2300-496f-913f-f3ab50105433

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_63.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_finite_support
import Theorems.hex_3e.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_exists_val_of_unitAt
import Theorems.hex_60.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_valAt_mul
import Theorems.hex_60.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_valAt_unique
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_unitAt_div
import Theorems.hex_61.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_valAt_of_unit
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod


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
theorem _root_.solution (hξ : IsCptGen ξ) (h : Γ.HasDeg L d) (e' : Ω) (f' : Γ.C.I → Ω) (r' : Γ.C.I → Γ.κ)
    (he' : L.IsGenAt ⟨centre Γ.η, Γ.η_spec⟩ e')
    (hf' : ∀ i, ∃ h : genPt ξ ⤳ centre (Γ.z i), L.IsGenAt ⟨centre (Γ.z i), h⟩ (f' i))
    (hr' : ∀ i, ValAt ξ Γ.η (e' / f' i) (r' i)) :
    (∀ i, r' i ≠ 0) ∧ {i | Γ.C.v i (r' i) ≠ 1}.Finite ∧
      ∑ᶠ i, (Γ.C.w i : ℤ) * (-WithZero.log (Γ.C.v i (r' i))) = d := by
  obtain ⟨e, f, r, he, hf, hr, hfin, hd⟩ := h
  obtain ⟨u, hu⟩ := valAt_of_unit Γ.η_spec (unitAt_div he' he)
  have key : ∀ i, Γ.C.v i (r' i) = Γ.C.v i (u : Γ.κ) * Γ.C.v i (r i) := by
    intro i
    obtain ⟨h, hi⟩ := hf i
    obtain ⟨h', hi'⟩ := hf' i
    obtain ⟨t, ht, hv⟩ := Γ.exists_val_of_unitAt i (unitAt_div hi hi')
    have h2 := CoordModel.valAt_mul (CoordModel.valAt_mul hu (hr i).2) ht
    have e0 := he.1
    have e1 := hi.1
    rw [show e' / e * (e / f i) * (f i / f' i) = e' / f' i by field_simp] at h2
    rw [CoordModel.valAt_unique hξ (hr' i) h2, map_mul, map_mul, hv, mul_one]
  have hu0 : ∀ i, Γ.C.v i (u : Γ.κ) ≠ 0 := fun i => by simp
  have hr0 : ∀ i, Γ.C.v i (r i) ≠ 0 := fun i => by simpa using (hr i).1
  refine ⟨fun i h0 => ?_, ((Γ.C.fin _ u.ne_zero).union hfin).subset fun i hi => ?_, ?_⟩
  · exact mul_ne_zero (hu0 i) (hr0 i) (by rw [← key, h0, map_zero])
  · by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hi (by rw [key, hc.1, hc.2, mul_one])
  · simp_rw [key, fun i => WithZero.log_mul (hu0 i) (hr0 i), neg_add, mul_add]
    rw [finsum_add_distrib (Γ.finite_support (Γ.C.fin _ u.ne_zero)) (Γ.finite_support hfin), hd]
    simp_rw [mul_neg]
    rw [finsum_neg_distrib, Γ.C.prod _ u.ne_zero, neg_zero, zero_add]
end HasDeg
end GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
