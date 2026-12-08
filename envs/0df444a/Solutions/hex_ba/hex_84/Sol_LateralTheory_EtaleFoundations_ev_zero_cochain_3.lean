-- Prove2me | solution 3 for LateralTheory.EtaleFoundations.ev_zero_cochain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:24:18.791693+00:00
-- url     : https://prove2.me/submissions/2f5aee8d-378b-4ce7-990b-36d7257b31a5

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Cochain; try unfold chains; try unfold obj; first | rfl | omega | ring | norm_num | simp_all | grind)
