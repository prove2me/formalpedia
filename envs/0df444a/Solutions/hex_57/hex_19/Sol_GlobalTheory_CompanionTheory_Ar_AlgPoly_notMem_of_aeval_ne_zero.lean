-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AlgPoly.notMem_of_aeval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:43:23.564826+00:00
-- url     : https://prove2.me/submissions/6e628f8d-96cd-4297-afcd-36918047edc3

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Theorems.hex_95.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_cone_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
theorem _root_.solution {y : (Σ k, ι k) → Ω} {h : MRing ι} {d : K → ℕ} (hh : IsMultiHomog h d)
    (h0 : aeval y h ≠ 0) : h ∉ mCoordIdeal y := by
  intro hmem
  change h ∈ RingHom.ker (mConeMap y) at hmem
  rw [RingHom.mem_ker, cone_form y hh] at hmem
  rcases mul_eq_zero.1 hmem with h1 | h1
  · exact h0 (MvPolynomial.C_eq_zero.1 h1)
  · exact (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (MvPolynomial.X_ne_zero k)) h1
end GlobalTheory.CompanionTheory.Ar.AlgPoly
