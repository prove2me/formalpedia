-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_counted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:36.841505+00:00
-- url     : https://prove2.me/submissions/635456c9-5f7c-4f5b-9be6-fe1325221504

import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {G1 : Type} {Hs L : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (σs : G1 → (Hs →L[ℂ] Hs)) (π1 : G1 → (L →L[ℂ] L)) (w0 : Hs) (P1 Re T : L →L[ℂ] L)
    (hP1 : IsStarProjection P1) (hRe : IsStarProjection Re) (hT1 : T = P1 ∘L Re) (hT2 : T = Re ∘L P1)
    (hrange : ((LinearMap.range (P1 : L →ₗ[ℂ] L) : Submodule ℂ L) : Set L) =
      {v | ∃ io : Hs →L[ℂ] L, (∀ g, io ∘L σs g = π1 g ∘L io) ∧ v = io w0})
    (hcomm : ∀ g, Re ∘L π1 g = π1 g ∘L Re)
    (hcyc : (Submodule.span ℂ (Set.range fun g => σs g w0)).topologicalClosure = ⊤)
    (Hm : Submodule ℂ (Hs →L[ℂ] L)) (hHm : ∀ Ψ, Ψ ∈ Hm ↔ ∀ g, Ψ ∘L σs g = π1 g ∘L Ψ) :
    IsStarProjection T ∧
      ∃ κ : (Hm.map ((ContinuousLinearMap.compL ℂ Hs L L Re) : (Hs →L[ℂ] L) →ₗ[ℂ] (Hs →L[ℂ] L))) ≃ₗ[ℂ]
          LinearMap.range (T : L →ₗ[ℂ] L),
        ∀ Φ, ((κ Φ : LinearMap.range (T : L →ₗ[ℂ] L)) : L) = (Φ : Hs →L[ℂ] L) w0 := by
  have hcm : Commute P1 Re := by
    show P1 * Re = Re * P1
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hT1, ← hT2]
  have hTP : IsStarProjection T := by
    rw [hT1]
    exact ⟨hP1.1.mul_of_commute hcm hRe.1, (hP1.2.commute_iff hRe.2).1 hcm⟩
  refine ⟨hTP, ?_⟩
  have hReRe : ∀ x, Re (Re x) = Re x := fun x => by
    have := hRe.1
    exact congrArg (fun A : L →L[ℂ] L => A x) this
  set E := Hm.map ((ContinuousLinearMap.compL ℂ Hs L L Re) : (Hs →L[ℂ] L) →ₗ[ℂ] (Hs →L[ℂ] L)) with hE
  have hmem : ∀ Φ : E, (Φ : Hs →L[ℂ] L) w0 ∈ LinearMap.range (T : L →ₗ[ℂ] L) := by
    rintro ⟨Φ, Ψ, hΨ, rfl⟩
    have h1 : Ψ w0 ∈ ((LinearMap.range (P1 : L →ₗ[ℂ] L) : Submodule ℂ L) : Set L) := by
      rw [hrange]
      exact ⟨Ψ, (hHm Ψ).1 hΨ, rfl⟩
    obtain ⟨u, hu⟩ := h1
    refine ⟨u, ?_⟩
    show T u = Re (Ψ w0)
    rw [hT2, ← hu]
    rfl
  let f : E →ₗ[ℂ] LinearMap.range (T : L →ₗ[ℂ] L) :=
    LinearMap.codRestrict _ (((ContinuousLinearMap.apply ℂ L w0 : (Hs →L[ℂ] L) →L[ℂ] L) :
      (Hs →L[ℂ] L) →ₗ[ℂ] L).comp E.subtype) hmem
  have hf : ∀ Φ : E, ((f Φ : LinearMap.range (T : L →ₗ[ℂ] L)) : L) = (Φ : Hs →L[ℂ] L) w0 := fun Φ => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨Φ, Ψ, hΨ, rfl⟩ h0
    have h0' : Re (Ψ w0) = 0 := congrArg Subtype.val h0
    apply Subtype.ext
    show (ContinuousLinearMap.compL ℂ Hs L L Re) Ψ = 0
    set Φ : Hs →L[ℂ] L := (ContinuousLinearMap.compL ℂ Hs L L Re) Ψ with hΦ
    have hle : Submodule.span ℂ (Set.range fun g => σs g w0) ≤ LinearMap.ker (Φ : Hs →ₗ[ℂ] L) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      show Re (Ψ (σs g w0)) = 0
      have a : Ψ (σs g w0) = π1 g (Ψ w0) := congrArg (fun A : Hs →L[ℂ] L => A w0) ((hHm Ψ).1 hΨ g)
      have b : Re (π1 g (Ψ w0)) = π1 g (Re (Ψ w0)) := congrArg (fun A : L →L[ℂ] L => A (Ψ w0)) (hcomm g)
      rw [a, b, h0', map_zero]
    have hcl := Submodule.topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker Φ)
    rw [hcyc] at hcl
    ext x
    exact hcl (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ Hs))
  have hsurj : Function.Surjective f := by
    rintro ⟨v, u, hu⟩
    have hu' : T u = v := hu
    have h1 : v ∈ ((LinearMap.range (P1 : L →ₗ[ℂ] L) : Submodule ℂ L) : Set L) := by
      refine ⟨Re u, ?_⟩
      show P1 (Re u) = v
      rw [← hu', hT1]
      rfl
    rw [hrange] at h1
    obtain ⟨io, hio, hv⟩ := h1
    refine ⟨⟨(ContinuousLinearMap.compL ℂ Hs L L Re) io, Submodule.mem_map_of_mem ((hHm io).2 hio)⟩, ?_⟩
    apply Subtype.ext
    show Re (io w0) = v
    rw [← hv, ← hu', hT2]
    exact hReRe _
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun Φ => rfl⟩
end Formalism.MainNotions.LeviCoordinates
