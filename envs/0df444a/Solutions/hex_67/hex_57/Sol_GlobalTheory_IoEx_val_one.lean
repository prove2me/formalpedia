-- Prove2me | solution 1 for GlobalTheory.IoEx.val_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:15:44.795455+00:00
-- url     : https://prove2.me/submissions/eb7afead-1096-4823-bff0-33f71e660276

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
variable {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
namespace GlobalTheory.IoEx
theorem _root_.solution : IsVal j n ψ (1 : HahnSeries ℚ Ω) 1 := by
  refine ⟨0, 1, fun _ => 1, fun _ => 1, fun _ => ⟨isIntegral_one, ?_⟩, fun r => ?_, by simp, ?_⟩
  · refine ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, HahnSeries.coeff_one, zp]
    by_cases hr : r = 0
    · subst hr; simp [HahnSeries.single_zero_one]
    · have : (r : ℚ) / (p : ℚ) ^ n ≠ 0 := div_ne_zero (by exact_mod_cast hr)
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
      simp [hr, this]
  · have : thL (1 : Lau p) = 0 := by
      ext r
      simp only [thL, HahnSeries.coeff_one, HahnSeries.coeff_zero]
      split_ifs with h <;> simp [h]
    simp [this]
end GlobalTheory.IoEx
