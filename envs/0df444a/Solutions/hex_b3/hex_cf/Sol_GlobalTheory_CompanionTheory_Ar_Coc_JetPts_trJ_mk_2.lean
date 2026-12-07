-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Coc.JetPts.trJ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:05.614479+00:00
-- url     : https://prove2.me/submissions/dcb837d1-3215-4c91-8948-b8d1b7d7e03d

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_b1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.JetPts
variable {X0 : Scheme.{0}} {k : Type} [Field k] (x : Sp k ⟶ X0)
theorem solution (κ : Type) {n M : ℕ} (h : n ≤ M) (P : MvPolynomial κ k) :
    trJ (k := k) κ h (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
