-- Prove2me | solution 1 for GlobalTheory.IncrZero.poly_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:58.530878+00:00
-- url     : https://prove2.me/submissions/1d59ec8d-e8ee-4bca-b812-25621114e166

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
variable {K : Type} [Field K]
namespace GlobalTheory.IncrZero
theorem _root_.solution {R L : Type} [CommRing R] [CommRing L] [Algebra K L] (ψ : Polynomial R →+* L) (Sb : Subalgebra K L)
    (hC : ∀ a, ψ (Polynomial.C a) ∈ Sb) (hX : ψ Polynomial.X ∈ Sb) (P : Polynomial R) : ψ P ∈ Sb := by
  refine Polynomial.induction_on P hC (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [map_add]; exact add_mem hp hq
  · rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX
end GlobalTheory.IncrZero
