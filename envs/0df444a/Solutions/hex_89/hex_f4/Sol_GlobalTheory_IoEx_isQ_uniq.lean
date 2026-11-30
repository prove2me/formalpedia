-- Prove2me | solution 1 for GlobalTheory.IoEx.isQ_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:25.474749+00:00
-- url     : https://prove2.me/submissions/8c441741-d548-4411-bfdc-0fa916541c64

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
import Theorems.hex_44.hex_56.Thm_GlobalTheory_IoEx_cross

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
theorem _root_.solution (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) (hint : ∀ z, z ∈ A ↔ IsInt p (j z))
    (halg : ∀ z, IsAlgZp p (j z)) {y : X.K} {v w : Ωl}
    (hv : IsQ X A j n ψ y v) (hw : IsQ X A j n ψ y w) : v = w := by
  obtain ⟨a, b, κ, S, xa, xb, hG, ha, hb, hxb, rfl⟩ := hv
  obtain ⟨a', b', κ', S', xa', xb', hG', ha', hb', hxb', rfl⟩ := hw
  rw [div_eq_div_iff hxb hxb']
  rcases A.mem_or_inv_mem (κ' / κ) with h | h
  · exact cross hclo hreb hint halg hG hG' h ha hb ha' hb'
  · rw [inv_div] at h
    exact (cross hclo hreb hint halg hG' hG h ha' hb' ha hb).symm
end GlobalTheory.IoEx
