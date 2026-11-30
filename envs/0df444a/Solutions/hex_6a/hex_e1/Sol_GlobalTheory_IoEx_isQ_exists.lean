-- Prove2me | solution 1 for GlobalTheory.IoEx.isQ_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:09:47.140425+00:00
-- url     : https://prove2.me/submissions/b2f6f9e7-b1b9-4387-aa73-72df1f72a135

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
import Theorems.hex_36.hex_0f.Thm_GlobalTheory_IoEx_val_ne
import Theorems.hex_9e.hex_13.Thm_GlobalTheory_IoEx_alg_mem_KT
import Theorems.hex_1a.hex_4b.Thm_GlobalTheory_IoEx_supp_exp
import Theorems.hex_8f.hex_73.Thm_GlobalTheory_IoEx_val_exists
import Theorems.hex_8c.hex_c3.Thm_GlobalTheory_IoEx_isQ_zero
import Theorems.hex_b9.hex_36.Thm_GlobalTheory_T_exists_primitive_expansion_quotient_level_one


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
theorem _root_.solution (hX : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero))
    (hpA : ((p : ℕ) : Ω) ∈ A.nonunits) (hclo : IsClo p Ωl) (hreb : IsReb T n ψ)
    (hint : ∀ z, z ∈ A ↔ IsInt p (j z)) (halg : ∀ z, IsAlgZp p (j z)) (y : X.K) (hy : y ∈ KT X (p ^ n)) :
    ∃ v, IsQ X A j n ψ y v := by
  by_cases h0 : y = 0
  · exact ⟨0, h0 ▸ isQ_zero⟩
  obtain ⟨a, b, κ, S, hκ, hrel, hPa, hPb, hinv, hS⟩ := GlobalTheory.T.exists_primitive_expansion_quotient_level_one ε X hX p A hpA y h0
  have hbK : b ∈ KT X (p ^ n) := by
    rw [KT, RingHom.mem_eqLocusField]
    exact hinv _
  have haK : a ∈ KT X (p ^ n) := by
    have e : a = algebraMap Ω X.K κ⁻¹ * (y * b) := by
      rw [hrel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
    rw [e]
    exact mul_mem (alg_mem_KT X _ _) (mul_mem hy hbK)
  have hca : ∀ r, (X.exp a).coeff r ∈ RS A S := fun r => ⟨hPa.1 r, (hS r).1⟩
  have hcb : ∀ r, (X.exp b).coeff r ∈ RS A S := fun r => ⟨hPb.1 r, (hS r).2⟩
  obtain ⟨xa, hxa⟩ := val_exists (n := n) (ψ := ψ) hclo hint halg hca
  obtain ⟨xb, hxb⟩ := val_exists (n := n) (ψ := ψ) hclo hint halg hcb
  exact ⟨_, a, b, κ, S, xa, xb, ⟨hκ, haK, hbK, hrel, fun r => ⟨hca r, hcb r⟩⟩, hxa, hxb,
    val_ne hclo hreb hint hPb (supp_exp hbK) hxb, rfl⟩
end GlobalTheory.IoEx
