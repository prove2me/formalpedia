-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ggeo.DerivFree.iter_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:47:21.66354+00:00
-- url     : https://prove2.me/submissions/cffe5cf3-8bb6-4c89-9fc5-42fefc720090

import Mathlib
import Definitions.hex_d3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DerivFree
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
theorem solution (D : Derivation k R R) (n : ℕ) (a b : R) :
    (⇑D)^[n] (a - b) = (⇑D)^[n] a - (⇑D)^[n] b := by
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
