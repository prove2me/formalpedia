-- Prove2me | solution 1 for GlobalTheory.MemLoc.TateTwist.le_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:56:17.39307+00:00
-- url     : https://prove2.me/submissions/e9c18de4-30d9-421b-ac84-6b535e548c17

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Theorems.hex_48.hex_46.Thm_GlobalTheory_CycTrace_normalised_trace_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TateTwist
theorem _root_.solution (n m : ℕ) (z : Om l) (hn : 1 ≤ n) (hz : IsPrimitiveRoot z (l ^ (n + m))) :
    l ^ m ≤ (minpoly (Fz (z ^ l ^ m)) z).natDegree := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral (Fz (z ^ l ^ m)) z := Algebra.IsIntegral.isIntegral z
  have hz0 : z ≠ 0 := hz.ne_zero (pow_pos (Fact.out : l.Prime).pos _).ne'
  have h0 := minpoly.aeval (Fz (z ^ l ^ m)) z
  rw [Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range] at h0
  have h := GlobalTheory.CycTrace.normalised_trace_bound l n m z hn hz (fun i => ((minpoly (Fz (z ^ l ^ m)) z).coeff i : Om l))
    (fun i => Subtype.property _)
  have e : ∑ i : Fin (l ^ m), ((minpoly (Fz (z ^ l ^ m)) z).coeff i : Om l) * z ^ (i : ℕ) = 0 := h0
  rw [e, norm_zero] at h
  have hl : 0 < ‖(l : Om l)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have h1 : ‖((minpoly (Fz (z ^ l ^ m)) z).coeff 0 : Om l)‖ ≤ 0 := nonpos_of_mul_nonpos_right h hl
  exact minpoly.coeff_zero_ne_zero hint hz0 (Subtype.ext (norm_le_zero_iff.1 h1))
end GlobalTheory.MemLoc.TateTwist
