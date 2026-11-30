-- Prove2me | solution 1 for GlobalTheory.T.exists_isHomogeneous_eval_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:07:33.746606+00:00
-- url     : https://prove2.me/submissions/a6e41a21-bc9f-44bf-a250-37a6bc131395

import Mathlib
import Definitions.hex_9c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompHomogeneousIsHomogeneous
import Mathlib
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompHomogeneousIsHomogeneousStatement
import Theorems.hex_5a.hex_ed.Thm_GlobalTheory_norm_comp_homogeneous_isHomogeneous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (n d : ℕ) (f : MvPolynomial (Fin n) L), f.IsHomogeneous d → ∃ F : MvPolynomial (Fin n × Fin (Module.finrank K L)) K, F.IsHomogeneous (d * Module.finrank K L) ∧ ∀ y : Fin n × Fin (Module.finrank K L) → K, MvPolynomial.eval y F = Algebra.norm K (MvPolynomial.eval (fun i => ∑ j, algebraMap K L (y (i, j)) * Module.finBasis K L j) f) := by
  first | exact @GlobalTheory.norm_comp_homogeneous_isHomogeneous | exact GlobalTheory.norm_comp_homogeneous_isHomogeneous | (intros; apply GlobalTheory.norm_comp_homogeneous_isHomogeneous <;> assumption)
end _root_.GlobalTheory.T
