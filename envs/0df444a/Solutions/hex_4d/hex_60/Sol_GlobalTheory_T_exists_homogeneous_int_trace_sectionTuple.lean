-- Prove2me | solution 1 for GlobalTheory.T.exists_homogeneous_int_trace_sectionTuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:05.806806+00:00
-- url     : https://prove2.me/submissions/c677ec48-cb8b-4ad5-9a85-cb8944dc0f56

import Mathlib
import Definitions.hex_dd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousIntTraceSectionTuple
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousIntTraceSectionTupleStatement
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_86.hex_04.Thm_GlobalTheory_HSAmp_TraceHom_trace_homog
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (D : ℕ) (x : Fin (D + 1) → K), (∀ j, x j ≠ 0) → AlgebraicIndependent ℤ (fun j : Fin D => x j.succ / x 0) → FiniteDimensional (ratF x) K → ∀ (q : ℕ) (w : K), (∀ l, IsIntegral (ratR x l) (w / x l ^ q)) → ∃ T : MvPolynomial (Fin (D + 1)) ℤ, T.IsHomogeneous q ∧ (Algebra.trace (ratF x) K (w / x 0 ^ q) : K) = aeval (fun l => x l / x 0) T := by
  first | exact @GlobalTheory.HSAmp.TraceHom.trace_homog | exact GlobalTheory.HSAmp.TraceHom.trace_homog | (intros; apply GlobalTheory.HSAmp.TraceHom.trace_homog <;> assumption)
end _root_.GlobalTheory.T
