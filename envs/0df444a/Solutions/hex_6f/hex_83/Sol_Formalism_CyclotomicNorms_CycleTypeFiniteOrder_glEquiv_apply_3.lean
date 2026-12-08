-- Prove2me | solution 3 for Formalism.CyclotomicNorms.CycleTypeFiniteOrder.glEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:58.759344+00:00
-- url     : https://prove2.me/submissions/6194b1eb-636f-46c3-9f26-d88c7696d6e2

import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_04.hex_f2.Def_Lemmata_GeneralBFactSecondBis_Imports
import Definitions.hex_9f.hex_9a.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_IrreducibilityOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.CyclotomicNorms Formalism.CyclotomicNorms.CycleTypeFiniteOrder
variable {K : Type*} [Field K] {N : ℕ}
theorem solution (A : GL (Fin N) K) (x : Fin N → K) : glEquiv A x = repGL A x := by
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
  | (try unfold glEquiv; try unfold repGL; first | rfl | simp_all | ring | omega | grind | aesop)
