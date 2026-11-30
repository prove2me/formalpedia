-- Prove2me | solution 1 for GlobalTheory.T.exists_nonzero_sub_C_not_mem_sq_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:38:36.054006+00:00
-- url     : https://prove2.me/submissions/3777362e-9282-4fde-96cd-4a01451d0821

import Mathlib
import Definitions.hex_ee.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAll
import Definitions.hex_ed.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAllStatement
import Theorems.hex_b7.hex_bb.Thm_GlobalTheory_reduced_fibres_almost_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A], ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal → algebraMap k[X] A (X - C α) ∉ Q ^ 2 := by
  first | exact @GlobalTheory.reduced_fibres_almost_all | exact GlobalTheory.reduced_fibres_almost_all | (intros; apply GlobalTheory.reduced_fibres_almost_all <;> assumption)
end _root_.GlobalTheory.T
