-- Prove2me | solution 1 for GlobalTheory.T.pure_family_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:25.922751+00:00
-- url     : https://prove2.me/submissions/a9e128a9-1b38-42b6-9815-830ea8fb02a4

import Mathlib
import Definitions.hex_33.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureFamilyDecomposition
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_41.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureFamilyDecompositionStatement
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Fl_pure_family_spans_pure_sublattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P) (p q : ℕ) (x : Fin p ⊕ Fin q → D.La) (n : ℕ), IsPure hP x → (∀ y : D.La, n • y ∈ Submodule.span (𝓞 E) (Set.range x)) → (∀ y : D.La, ∃ a ∈ PureType.lat hP (sgnRt H true), ∃ b ∈ PureType.lat hP (sgnRt H false), n • y = a + b) ∧ (∀ y ∈ PureType.lat hP (sgnRt H true), n • y ∈ Submodule.span (𝓞 E) (Set.range (x ∘ Sum.inl))) ∧ ∀ y ∈ PureType.lat hP (sgnRt H false), n • y ∈ Submodule.span (𝓞 E) (Set.range (x ∘ Sum.inr)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fl.pure_family_spans_pure_sublattice | exact GlobalTheory.CompanionTheory.Ar.Fl.pure_family_spans_pure_sublattice | (intros; apply GlobalTheory.CompanionTheory.Ar.Fl.pure_family_spans_pure_sublattice <;> assumption)
