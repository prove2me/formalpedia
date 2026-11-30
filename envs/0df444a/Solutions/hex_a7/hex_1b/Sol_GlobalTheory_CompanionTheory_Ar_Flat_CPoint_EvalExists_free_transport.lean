-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.free_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:39.486221+00:00
-- url     : https://prove2.me/submissions/1b75e779-3af8-479e-8299-65ea0f2b7b7c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
import Theorems.hex_df.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_ev_mem_span
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
theorem _root_.solution {Ω W J K C X A : Type} [Field Ω] [AddCommGroup W] [Module Ω W] [Fintype J] [Fintype K]
    (B : Module.Basis J Ω W) (T : Module.Basis K Ω W) (R R' : Subring Ω) (hR : R ≤ R')
    (hBT : Submodule.span R (Set.range B) = Submodule.span R (Set.range T))
    (L : Submodule R' W) (hB : ∀ j, B j ∈ L) (hT : ∀ q, T q ∈ L)
    [Field C] [AddCommGroup X] [Module C X] [CommRing A] [Algebra A C] [Module A X] [IsScalarTower A C X]
    (F : Module.Basis J C X) (ψ : R' →+* C) (ev : L →ₛₗ[ψ] X) (hF : ∀ j, ev ⟨B j, hB j⟩ = F j)
    (hψ : ∀ r : R, ψ ⟨r, hR r.2⟩ ∈ (algebraMap A C).range) :
    LinearIndependent C (fun q => ev ⟨T q, hT q⟩) ∧
      Submodule.span A (Set.range F) = Submodule.span A (Set.range fun q => ev ⟨T q, hT q⟩) := by
  have h1 : ∀ j, F j ∈ Submodule.span A (Set.range fun q => ev ⟨T q, hT q⟩) := fun j => by
    rw [← hF j]
    refine ev_mem_span R R' hR L (fun q => ⟨T q, hT q⟩) (fun j => ⟨B j, hB j⟩) (fun j => ?_) ψ ev hψ j
    show B j ∈ Submodule.span R (Set.range T)
    rw [← hBT]
    exact Submodule.subset_span ⟨j, rfl⟩
  have h2 : ∀ q, ev ⟨T q, hT q⟩ ∈ Submodule.span A (Set.range F) := fun q => by
    have := ev_mem_span (A := A) R R' hR L (fun j => ⟨B j, hB j⟩) (fun q => ⟨T q, hT q⟩) (fun q => ?_) ψ ev hψ q
    · simpa only [hF] using this
    · show T q ∈ Submodule.span R (Set.range B)
      rw [hBT]
      exact Submodule.subset_span ⟨q, rfl⟩
  have hspan : Submodule.span A (Set.range F) = Submodule.span A (Set.range fun q => ev ⟨T q, hT q⟩) :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h1 j))
      (Submodule.span_le.2 (by rintro _ ⟨q, rfl⟩; exact h2 q))
  refine ⟨?_, hspan⟩
  have htop : (⊤ : Submodule C X) ≤ Submodule.span C (Set.range fun q => ev ⟨T q, hT q⟩) := by
    rw [← F.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.span_subset_span A C _ (h1 j)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank htop ?_
  rw [Module.finrank_eq_card_basis F, ← Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis T]
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
