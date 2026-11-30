-- Prove2me | solution 1 for GlobalTheory.IoEx.val_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:13.060137+00:00
-- url     : https://prove2.me/submissions/04d45c77-847b-49cc-8d03-7f665e12757e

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
import Theorems.hex_48.hex_0e.Thm_GlobalTheory_IoEx_exists_restrict
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IoEx_exists_ev
import Theorems.hex_18.hex_dc.Thm_GlobalTheory_IoEx_castM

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
omit [IsAlgClosure ℚ Ω]
namespace GlobalTheory.IoEx
theorem _root_.solution (hclo : IsClo p Ωl) (hint : ∀ z, z ∈ A ↔ IsInt p (j z)) (halg : ∀ z, IsAlgZp p (j z))
    {φ : HahnSeries ℚ Ω} {S : Finset Ω} (hc : ∀ r, φ.coeff r ∈ RS A S) : ∃ x, IsVal j n ψ φ x := by
  obtain ⟨C, hC⟩ := exists_restrict (pow_pos (Fact.out : p.Prime).pos n) φ
  obtain ⟨x, x', h⟩ := exists_ev hclo ψ j halg S C
    (fun r => ⟨by rw [hC r]; exact (hint _).1 (hc _).1, by rw [hC r]; exact (hc _).2⟩)
  have e : (fun r : ℤ => j (C.coeff r)) = fun r : ℤ => j (φ.coeff ((r : ℚ) / (p : ℚ) ^ n)) := by
    funext r; rw [hC, castM]
  rw [e] at h
  exact ⟨x, x', h⟩
end GlobalTheory.IoEx
