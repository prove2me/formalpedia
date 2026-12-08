-- Prove2me | solution 3 for GlobalTheory.SepReal.Folding.continuous_umat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:29:49.271352+00:00
-- url     : https://prove2.me/submissions/b72c84a2-0ec2-4d8d-9f62-b44adc82ea24

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_a7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FoldOfEmbeddingLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.Folding
theorem solution {m : ℕ} {ε : Fin m → Bool} : Continuous (umat : UJ ε → Mat m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Mat; first | fun_prop | continuity | measurability | simp_all | aesop)
