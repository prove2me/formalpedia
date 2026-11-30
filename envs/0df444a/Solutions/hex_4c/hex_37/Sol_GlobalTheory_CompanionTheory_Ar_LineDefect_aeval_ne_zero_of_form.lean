-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineDefect.aeval_ne_zero_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:11:34.586841+00:00
-- url     : https://prove2.me/submissions/c2122533-4858-4729-b486-f6fca9821c95

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines
import Theorems.hex_a1.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_cone_of_form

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
theorem _root_.solution {y : (Σ k, ι k) → Ω} {s : MRing ι} {d : K → ℕ} (hs : IsMultiHomog s d)
    (h : s ∉ mCoordIdeal y) : aeval y s ≠ 0 := by
  intro h0
  refine h ?_
  change mConeMap y s = 0
  have e : mConeMap y s = aeval (fun p => (MvPolynomial.X p.1 : MvPolynomial K Ω) * MvPolynomial.C (y p)) s := by
    simp only [mConeMap, mul_comm]
  rw [e, cone_of_form y hs, h0, map_zero, mul_zero]
end GlobalTheory.CompanionTheory.Ar.LineDefect
