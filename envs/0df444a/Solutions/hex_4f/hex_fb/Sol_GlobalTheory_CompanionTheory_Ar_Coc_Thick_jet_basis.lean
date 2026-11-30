-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.jet_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:28.583127+00:00
-- url     : https://prove2.me/submissions/fa02c92b-0679-4bfc-a6af-c05f6bfcc9a4

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution (k : Type) [Field k] (m : ℕ) :
    ∃ b : Module.Basis (Fin (m + 1)) k (Jet k Unit m),
      ∀ i : Fin (m + 1), b i = (Ideal.Quotient.mk (orig k Unit ^ (m + 1)) (MvPolynomial.X ())) ^ (i : ℕ) := by
  let φ : MvPolynomial Unit k ≃ₐ[k] k[X] := MvPolynomial.pUnitAlgEquiv k
  have hX : φ (MvPolynomial.X ()) = X := by simp [φ]
  have hI : Ideal.span {(X : k[X]) ^ (m + 1)} = (orig k Unit ^ (m + 1)).map (φ : MvPolynomial Unit k →+* k[X]) := by
    rw [Ideal.map_pow, orig, Ideal.map_span, ← Ideal.span_singleton_pow]
    congr 2
    ext p
    simp [hX]
    exact eq_comm
  let E : Jet k Unit m ≃ₐ[k] AdjoinRoot ((X : k[X]) ^ (m + 1)) := Ideal.quotientEquivAlg _ _ φ hI
  let pb := AdjoinRoot.powerBasis' (monic_X_pow (R := k) (m + 1))
  have hd : pb.dim = m + 1 := by simp [pb]
  refine ⟨(pb.basis.map E.symm.toLinearEquiv).reindex (finCongr hd), fun i => ?_⟩
  have hE : E (Ideal.Quotient.mk _ (MvPolynomial.X ())) = AdjoinRoot.root _ := by
    have h : E (Ideal.Quotient.mk _ (MvPolynomial.X ())) = Ideal.Quotient.mk _ (φ (MvPolynomial.X ())) := rfl
    rw [h, hX]
    rfl
  simp [pb]
  rw [← hE, AlgEquiv.symm_apply_apply]
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
