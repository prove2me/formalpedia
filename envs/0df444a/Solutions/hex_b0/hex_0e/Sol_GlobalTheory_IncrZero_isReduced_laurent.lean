-- Prove2me | solution 1 for GlobalTheory.IncrZero.isReduced_laurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:49.091755+00:00
-- url     : https://prove2.me/submissions/a6ed6083-5d9a-41c9-9097-5c277ebfc26f

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
import Theorems.hex_77.hex_60.Thm_GlobalTheory_IncrZero_isReduced_poly
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero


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
variable {R : Type} [CommRing R]
namespace GlobalTheory.IncrZero
theorem _root_.solution [IsReduced R] : IsReduced (LaurentPolynomial R) := by
  haveI := isReduced_poly (R := R)
  refine ⟨fun q ⟨k, hk⟩ => ?_⟩
  obtain ⟨n, f, hf⟩ := exists_T_pow q
  have h1 : Polynomial.toLaurent (f ^ k) = 0 := by rw [map_pow, hf, mul_pow, hk, zero_mul]
  rw [Polynomial.toLaurent_eq_zero] at h1
  have h2 : f = 0 := IsReduced.eq_zero _ ⟨k, h1⟩
  rw [h2, map_zero] at hf
  have h3 : q = q * T (n : ℤ) * T (-(n : ℤ)) := by rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  rw [h3, ← hf, zero_mul]
end GlobalTheory.IncrZero
