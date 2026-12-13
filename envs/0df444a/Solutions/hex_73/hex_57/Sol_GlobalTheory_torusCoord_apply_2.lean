-- Prove2me | solution 2 for GlobalTheory.torusCoord_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:37.232787+00:00
-- url     : https://prove2.me/submissions/50b9dff8-547c-457b-bebf-02297947b6c7

import Mathlib
import Definitions.hex_4c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteOfIsClosedTorusZariskiOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology
open GlobalTheory
open AddMonoidAlgebra
variable {R : Type*} [CommRing R] {X : Type*} [AddCommGroup X] {ι : Type*}
theorem solution (b : Module.Basis ι ℤ X) (t : Multiplicative X →* Rˣ) (i : ι) :
    torusCoord R b t i = t (Multiplicative.ofAdd (b i)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold torusCoord; try unfold Multiplicative.ofAdd; first | rfl | simp_all | ring | omega | grind | aesop)
