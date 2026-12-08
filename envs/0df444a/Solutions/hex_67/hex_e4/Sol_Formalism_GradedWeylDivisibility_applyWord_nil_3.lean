-- Prove2me | solution 3 for Formalism.GradedWeylDivisibility.applyWord_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:51:57.919418+00:00
-- url     : https://prove2.me/submissions/bee73979-4715-4667-851b-591933802d36

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_67.hex_1a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowdivLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
theorem solution (R : Type*) [CommRing R] {r n : ℕ} (f : MvPolynomial (Fin r × Fin n) R) :
    applyWord R [] f = f := by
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
  | (try unfold applyWord; first | rfl | simp_all | ring | omega | grind | aesop)
