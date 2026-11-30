-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.stable_of_isFreeOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:25.382503+00:00
-- url     : https://prove2.me/submissions/b3e6aeda-032e-4532-89b1-8ee1b536e1df

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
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
theorem _root_.solution {E K V A : Type} [Field E] [NumberField E] [CommRing A] [Field K] [Algebra A K]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V] {ρ : 𝓞 E →+* Module.End K V}
    {X : Submodule A V} {N : ℕ} {t : Fin N → V} (h : HT.IsFreeOn ρ X t) (a : 𝓞 E) :
    ∀ x ∈ X, ρ a x ∈ X := by
  intro x hx
  rw [h.2.2] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    have e : ρ a (ρ (RingOfIntegers.basis E q.2) (t q.1)) =
        ∑ j, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E q.2) j) •
          ρ (RingOfIntegers.basis E j) (t q.1) := by
      have := congrArg (fun y => ρ y (t q.1)) ((RingOfIntegers.basis E).sum_repr (a * RingOfIntegers.basis E q.2))
      simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, map_mul, Module.End.mul_apply] at this
      exact this.symm
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨(q.1, j), rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ hx
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
