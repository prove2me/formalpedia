-- Prove2me | solution 1 for GlobalTheory.norm_surjective_of_is_c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:18.677865+00:00
-- url     : https://prove2.me/submissions/6df3010f-2119-41ba-b760-3d21c36d6788

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinatesStatement
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjective
import Theorems.hex_b3.hex_b9.Thm_GlobalTheory_norm_surjective_of_norm_form
import Theorems.hex_bd.hex_df.Thm_GlobalTheory_T_algebraNorm_eq_homogeneous_polynomial_in_coordinates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], IsFirstChernClassOfLineBundle K →
    ∀ b : K, b ≠ 0 → ∃ x : L, Algebra.norm K x = b := by
  intro K L _ _ _ _ hC b _
  obtain ⟨f, hf, hnorm⟩ := GlobalTheory.T.algebraNorm_eq_homogeneous_polynomial_in_coordinates K L
  exact norm_surjective_of_norm_form hC _ Module.finrank_pos (Module.finBasis K L) f hf hnorm
    (fun a => Algebra.norm_algebraMap a) b
end GlobalTheory
