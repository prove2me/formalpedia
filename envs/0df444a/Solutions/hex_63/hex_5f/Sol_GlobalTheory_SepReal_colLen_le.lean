-- Prove2me | solution 1 for GlobalTheory.SepReal.colLen_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:03.258132+00:00
-- url     : https://prove2.me/submissions/314770db-1c33-470c-9d32-a79b030a9907

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws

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
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
variable (e : Option (Fin n) ≃ Fin (n + 1))
namespace GlobalTheory.SepReal
theorem _root_.solution (g : Mat (n + 1)) : colLen e g ≤ hsn g := by
  unfold colLen hsn
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => ?_
  exact Finset.single_le_sum (f := fun b => ‖g a b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
end GlobalTheory.SepReal
