-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.finite_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:59:05.944142+00:00
-- url     : https://prove2.me/submissions/8161b8ca-1b48-4c35-84b5-e285be6d4abe

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution {o A B : Type} [CommRing o] [CommRing A] [CommRing B] [Algebra o Ω'] (φ : A →+* B)
    (v : A →+* Ω) (v' : B →+* Ω') (i : Ω →+* Ω') (hv' : Function.Injective v')
    (hc : ∀ a, v' (φ a) = i (v a)) (R₀ : Subalgebra o Ω') (hR : ∀ r ∈ R₀, ∃ a, i (v a) = r) (s : Finset Ω')
    (hs : ∀ t ∈ s, ∃ b, v' b = t) (hb : ∀ b, v' b ∈ Submodule.span R₀ (s : Set Ω')) : φ.Finite := by
  classical
  choose! σ hσ using hs
  letI := φ.toAlgebra
  have hsm : ∀ a (b : B), a • b = φ a * b := fun a b => Algebra.smul_def a b
  have key : ∀ z ∈ Submodule.span R₀ (s : Set Ω'),
      ∃ b ∈ Submodule.span A ((s.image σ : Finset B) : Set B), v' b = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem t ht =>
      exact ⟨σ t, Submodule.subset_span (by simpa using ⟨t, ht, rfl⟩), hσ t ht⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨b', hb', rfl⟩ := hy
      exact ⟨b + b', Submodule.add_mem _ hb hb', map_add _ _ _⟩
    | smul r x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha⟩ := hR r r.2
      refine ⟨a • b, Submodule.smul_mem _ a hb, ?_⟩
      rw [hsm, map_mul, hc, ha]
      rfl
  refine ⟨⟨s.image σ, ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  obtain ⟨b', hb', e⟩ := key _ (hb b)
  rwa [← hv' e]
end GlobalTheory.CompanionTheory.Ar.ChartFin
