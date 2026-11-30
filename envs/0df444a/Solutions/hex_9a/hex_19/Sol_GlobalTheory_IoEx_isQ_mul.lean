-- Prove2me | solution 1 for GlobalTheory.IoEx.isQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:19.104762+00:00
-- url     : https://prove2.me/submissions/46e94c59-b4f8-45bd-bfba-333565560c06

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
import Theorems.hex_a2.hex_f6.Thm_GlobalTheory_IoEx_val_mul
import Theorems.hex_f3.hex_87.Thm_GlobalTheory_IoEx_RS_mono
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_IoEx_coeff_mul_mem
import Theorems.hex_1a.hex_4b.Thm_GlobalTheory_IoEx_supp_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable [IsAlgClosure ℚ Ω] {X : GlobalTheory.KZ.Tower Ω ε} {A : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
  {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
namespace GlobalTheory.IoEx
theorem _root_.solution (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) {y1 y2 : X.K} {v1 v2 : Ωl}
    (h1 : IsQ X A j n ψ y1 v1) (h2 : IsQ X A j n ψ y2 v2) : IsQ X A j n ψ (y1 * y2) (v1 * v2) := by
  classical
  obtain ⟨a1, b1, κ1, S1, xa1, xb1, ⟨hκ1, ha1K, hb1K, hr1, hc1⟩, ha1, hb1, hxb1, rfl⟩ := h1
  obtain ⟨a2, b2, κ2, S2, xa2, xb2, ⟨hκ2, ha2K, hb2K, hr2, hc2⟩, ha2, hb2, hxb2, rfl⟩ := h2
  refine ⟨a1 * a2, b1 * b2, κ1 * κ2, S1 ∪ S2, xa1 * xa2, xb1 * xb2,
    ⟨mul_ne_zero hκ1 hκ2, mul_mem ha1K ha2K, mul_mem hb1K hb2K, ?_, fun r => ⟨?_, ?_⟩⟩, ?_, ?_,
    mul_ne_zero hxb1 hxb2, ?_⟩
  · rw [map_mul]
    linear_combination (y2 * b2) * hr1 + (algebraMap Ω X.K κ1 * a1) * hr2
  · rw [map_mul]
    exact coeff_mul_mem _ (fun r => RS_mono Finset.subset_union_left (hc1 r).1)
      (fun r => RS_mono Finset.subset_union_right (hc2 r).1) r
  · rw [map_mul]
    exact coeff_mul_mem _ (fun r => RS_mono Finset.subset_union_left (hc1 r).2)
      (fun r => RS_mono Finset.subset_union_right (hc2 r).2) r
  · rw [map_mul]; exact val_mul hclo hreb (supp_exp ha1K) (supp_exp ha2K) ha1 ha2
  · rw [map_mul]; exact val_mul hclo hreb (supp_exp hb1K) (supp_exp hb2K) hb1 hb2
  · rw [map_mul]
    field_simp
end GlobalTheory.IoEx
