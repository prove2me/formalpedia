-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineDefect.cone_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:53:44.369569+00:00
-- url     : https://prove2.me/submissions/2bb9f509-9019-4f8e-9921-dd66fbe2ae5d

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_map_aeval_int
import Theorems.hex_08.hex_7d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LineDefect_aeval_eq_eval__74216d681878
import Theorems.hex_1c.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_aeval_blockScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineDefect
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.LineDefect
theorem _root_.solution {R : Type} [CommRing R] (b : (Σ k, ι k) → R) {s : MRing ι} {d : K → ℕ}
    (hs : IsMultiHomog s d) :
    aeval (fun p => (MvPolynomial.X p.1 : MvPolynomial K R) * MvPolynomial.C (b p)) s =
      (∏ k, MvPolynomial.X k ^ d k) * MvPolynomial.C (aeval b s) := by
  have h := aeval_blockScale hs (fun k => (MvPolynomial.X k : MvPolynomial K R)) fun p => MvPolynomial.C (b p)
  rw [map_aeval_int MvPolynomial.C b s]
  simp only [aeval_eq_eval₂] at h ⊢
  exact h
end GlobalTheory.CompanionTheory.Ar.LineDefect
