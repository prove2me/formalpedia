-- Prove2me | solution 2 for GlobalTheory.DetProdCells.jac_prod_det_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:12.779982+00:00
-- url     : https://prove2.me/submissions/941ca3ec-7f9b-4d82-b835-73963c1479b9

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_3a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquivStatement
import Definitions.hex_db.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCellFunctorApplyStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationLeft
import Theorems.hex_41.hex_71.Thm_GlobalTheory_DetProdCells_cell_first_step
import Theorems.hex_60.hex_5c.Thm_GlobalTheory_DetProdCells_cell_other_scalar
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_25.hex_9f.Thm_GlobalTheory_DetProdCells_assemble
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetProdCells
set_option maxHeartbeats 1000000
namespace GlobalTheory.DetProdCells
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ) (e : Fin 1 ⊕ Fin (u + v) ≃ Fin (u + 1 + v)) (ϖ : kˣ), ∃ (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e (prod₂ (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)))), Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧ ∃ t₀ : Fin N, Nonempty ((subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (detRep (Fin 1) (χ₁ * absPow k (-(u : ℂ) / 2))) (prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂)))) ∧ ∀ t, t ≠ t₀ → ∀ w ∈ (S t.succ).toSubmodule, jac₂ e (prod₂ (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) w - (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ) • w ∈ (S t.castSucc).toSubmodule := by
  intro k _ _ _ _ hG χ₁ χ₂ h₁ h₂ u v e ϖ
  have hJ : JacquetOfInducedFiltration k := hG k
  have H := hJ Bool Bool (Fin (u + 1 + v)) (Two (Fin (u + 1)) (Fin v)) (Two (Fin 1) (Fin (u + v)))
    (two (stdSum (rfl : u + 1 + v = u + 1 + v))) (two e)
  obtain ⟨N, H⟩ := H
  obtain ⟨b, hb⟩ := H
  have hc : Continuous (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom :=
    continuous_prodMk.2 ⟨continuous_apply _, continuous_apply _⟩
  have hsm : IsSmooth ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom) :=
    isSmooth_comp (isSmooth_extTensor ((isSmooth_ofChar_iff _).2 h₁.detChar)
      ((isSmooth_ofChar_iff _).2 h₂.detChar)) _ hc
  have HS := hb (TensorProduct ℂ ℂ ℂ) ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom) hsm
  obtain ⟨S, hmono, h0, htop, hS⟩ := HS
  have ht₀ : b (b.symm (cellFirst u v)) = cellFirst u v := b.apply_symm_apply _
  exact ⟨N, assemble _ (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom S hmono h0 htop _
    (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ)
    (b.symm (cellFirst u v)) (cell_first_step χ₁ χ₂ h₁ h₂ u v _ ht₀ _ (hS _))
    (fun t ht => cell_other_scalar χ₁ χ₂ u v (b t) (fun h => ht (b.injective (h.trans ht₀.symm))) ϖ _ (hS t))⟩
end GlobalTheory.DetProdCells
