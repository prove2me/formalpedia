-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.ev_zero_cochain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:34:26.277092+00:00
-- url     : https://prove2.me/submissions/01e53a14-8bba-4eaf-9910-1d6f14cdf962

import Definitions.hex_c8.hex_65.Def_Development_EtaleCohomology_TateTwists_CupGradedCommOfFlip
import Definitions.hex_2b.hex_c7.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
theorem solution {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
