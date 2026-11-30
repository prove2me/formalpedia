-- Prove2me | solution 1 for GlobalTheory.IoEx.cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:01.656206+00:00
-- url     : https://prove2.me/submissions/6d334580-5f96-4d55-8b5d-7aa17daef32d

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
import Theorems.hex_ef.hex_54.Thm_GlobalTheory_IoEx_val_uniq
import Theorems.hex_a2.hex_f6.Thm_GlobalTheory_IoEx_val_mul
import Theorems.hex_b9.hex_9e.Thm_GlobalTheory_IoEx_val_smul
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
theorem _root_.solution (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) (hint : ∀ z, z ∈ A ↔ IsInt p (j z))
    (halg : ∀ z, IsAlgZp p (j z)) {y a b a' b' : X.K} {κ κ' : Ω} {S S' : Finset Ω} {xa xb xa' xb' : Ωl}
    (hG : Good X A p n y a b κ S) (hG' : Good X A p n y a' b' κ' S') (hl : κ' / κ ∈ A)
    (ha : IsVal j n ψ (X.exp a) xa) (hb : IsVal j n ψ (X.exp b) xb)
    (ha' : IsVal j n ψ (X.exp a') xa') (hb' : IsVal j n ψ (X.exp b') xb') :
    j κ * xa * xb' = j κ' * xa' * xb := by
  obtain ⟨hκ, haK, hbK, hrel, -⟩ := hG
  obtain ⟨hκ', haK', hbK', hrel', -⟩ := hG'
  have hκl : κ * (κ' / κ) = κ' := by field_simp
  have hK : a * b' = algebraMap Ω X.K (κ' / κ) * (a' * b) := by
    have h1 : algebraMap Ω X.K κ * (a * b') = algebraMap Ω X.K κ * (algebraMap Ω X.K (κ' / κ) * (a' * b)) := by
      rw [← mul_assoc (algebraMap Ω X.K κ) (algebraMap Ω X.K (κ' / κ)), ← map_mul, hκl]
      calc algebraMap Ω X.K κ * (a * b') = (algebraMap Ω X.K κ * a) * b' := by ring
        _ = (y * b) * b' := by rw [hrel]
        _ = (y * b') * b := by ring
        _ = (algebraMap Ω X.K κ' * a') * b := by rw [hrel']
        _ = algebraMap Ω X.K κ' * (a' * b) := by ring
    exact mul_left_cancel₀ ((map_ne_zero _).2 hκ) h1
  have v1 : IsVal j n ψ (X.exp (a * b')) (xa * xb') := by
    rw [map_mul]; exact val_mul hclo hreb (supp_exp haK) (supp_exp hbK') ha hb'
  have v2 : IsVal j n ψ (X.exp (algebraMap Ω X.K (κ' / κ) * (a' * b))) (j (κ' / κ) * (xa' * xb)) := by
    rw [map_mul, AlgHom.commutes, map_mul]
    exact val_smul hclo hreb _ ((hint _).1 hl) (halg _)
      (val_mul hclo hreb (supp_exp haK') (supp_exp hbK) ha' hb)
  rw [hK] at v1
  have e := val_uniq hclo hreb v1 v2
  rw [← hκl, map_mul]
  linear_combination (j κ) * e
end GlobalTheory.IoEx
