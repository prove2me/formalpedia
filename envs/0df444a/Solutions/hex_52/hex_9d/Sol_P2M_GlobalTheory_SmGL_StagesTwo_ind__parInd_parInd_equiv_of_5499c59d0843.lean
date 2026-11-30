-- Prove2me | solution 1 for P2M_GlobalTheory_SmGL_StagesTwo_ind__parInd_parInd_equiv_of_5499c59d0843
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:10.615573+00:00
-- url     : https://prove2.me/submissions/324296c9-3b3b-4a34-aca7-be225f0a6caa

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
import Theorems.hex_7d.hex_a5.Thm_GlobalTheory_SmGL_StagesTwo_stage_one
import Theorems.hex_eb.hex_34.Thm_GlobalTheory_SmGL_StagesTwo_midChar_midProj
import Theorems.hex_2f.hex_7b.Thm_GlobalTheory_SmGL_StagesTwo_stage_two
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL.StagesTwo
theorem _root_.solution (E : (Σ c, m c) ≃ n) (h : a ⊕ b ≃ n)
    (ψ₀ : (Σ i, m (toLex (Sum.inl i))) ≃ a) (ψ₁ : (Σ j, m (toLex (Sum.inr j))) ≃ b)
    (h0 : ∀ i x, h (.inl (ψ₀ ⟨i, x⟩)) = E ⟨toLex (.inl i), x⟩)
    (h1 : ∀ j x, h (.inr (ψ₁ ⟨j, x⟩)) = E ⟨toLex (.inr j), x⟩)
    (ρ₀ : Representation ℂ (Levi k fun i => m (toLex (Sum.inl i))) V)
    (ρ₁ : Representation ℂ (Levi k fun j => m (toLex (Sum.inr j))) W) (σ : Representation ℂ (Levi k m) U)
    (κ : V ⊗[ℂ] W ≃ₗ[ℂ] U)
    (hκ : ∀ g x, σ g (κ x) = κ (TensorProduct.map (ρ₀ fun i => g (toLex (.inl i)))
      (ρ₁ fun j => g (toLex (.inr j))) x)) :
    Nonempty ((ind₂ h (extTensor (parInd ψ₀ ρ₀) (parInd ψ₁ ρ₁))).Equiv (parInd E σ)) := by
  have hA := stage_one h ψ₁ (parInd ψ₀ ρ₀) ρ₁ (midRep k h ψ₁ ρ₁ (parInd ψ₀ ρ₀))
    (TensorProduct.comm ℂ _ _) fun q hq hb x => by
      have e := midChar_midProj h ψ₁ (⟨q, hq⟩ : mid k h ψ₁)
      show (midChar k ψ₁ (midProj k h ψ₁ ⟨q, hq⟩) : ℂ) • TensorProduct.map (ρ₁ (leviProj k ψ₁ ⟨_, hb⟩))
        (parInd ψ₀ ρ₀ (blocks k h q).1) (TensorProduct.comm ℂ _ _ x) = _
      rw [e, TensorProduct.map_comm]
      rfl
  have hB := stage_two E h ψ₀ ψ₁ h0 h1 ρ₀ ρ₁ σ κ hκ
  exact ⟨hA.some.trans hB.some⟩
end GlobalTheory.SmGL.StagesTwo
