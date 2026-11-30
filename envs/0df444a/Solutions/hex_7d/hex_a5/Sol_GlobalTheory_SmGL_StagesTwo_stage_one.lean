-- Prove2me | solution 1 for GlobalTheory.SmGL.StagesTwo.stage_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:25:58.793615+00:00
-- url     : https://prove2.me/submissions/b45ef6c3-6510-49b7-998c-c4af544e59d9

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f4.hex_90.Thm_GlobalTheory_SmGL_MultiIrr_exists_parab_mul
import Theorems.hex_2f.hex_6a.Thm_GlobalTheory_SmGL_MultiIrr_smInd_stages
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_92.Thm_GlobalTheory_SmGL_continuous_leviEmb
import Theorems.hex_44.hex_d9.Thm_GlobalTheory_SmGL_continuous_leviTwo
import Theorems.hex_d8.hex_a8.Thm_GlobalTheory_SmGL_isSmoothChar_deltaHalf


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
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {β : Type} [Fintype β] [LinearOrder β] {m : β → Type} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL.StagesTwo
theorem _root_.solution (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) (σ₀ : Representation ℂ (GL a k) V)
    (ρ : Representation ℂ (Levi k m) W) (σ : Representation ℂ (mid k h ψ) U) (κ : V ⊗[ℂ] W ≃ₗ[ℂ] U)
    (hσ : ∀ (q : parab k (two h)) (hq : (q : GL n k) ∈ mid k h ψ) (hb : (blocks k h q).2 ∈ parab k ψ) x,
      σ ⟨q, hq⟩ (κ x) = ((deltaHalf k (Two a b) (leviProj k (two h) q) *
        deltaHalf k m (leviProj k ψ ⟨_, hb⟩) : ℂˣ) : ℂ) •
        κ (TensorProduct.map (σ₀ (blocks k h q).1) (ρ (leviProj k ψ ⟨_, hb⟩)) x)) :
    Nonempty ((ind₂ h (extTensor σ₀ (parInd ψ ρ))).Equiv (smInd (mid k h ψ) σ)) := by
  let j := ((emb₂ k h).comp (MonoidHom.inr _ _)).codRestrict (parab k (two h))
    fun _ => leviEmb_mem_parab k _ _
  refine smInd_stages (P' := parab k ψ) (mid_le k h ψ) (blocks k h) j ?_ (fun x => ?_)
    (fun q => coe_mem_mid k h ψ q) SplitFlip.isCompact_KO (fun x => exists_parab_mul _ x)
    ((deltaHalf k _).comp (leviTwo k _ _).toMonoidHom) ?_ σ₀ _ σ κ (fun q h1 h2 x => ?_) _ fun q x => rfl
  · exact (continuous_leviEmb k _).comp ((continuous_leviTwo k).comp (Continuous.prodMk_right 1))
  · exact (leviTwo k _ _).symm_apply_eq.2 (leviProj_leviEmb k _ _)
  · have h1' : IsSmoothChar (((deltaHalf k _).comp
        (leviTwo k a b).toMonoidHom).comp (MonoidHom.inr _ _)) :=
      ((isSmoothChar_deltaHalf k).comp _ (continuous_leviTwo k)).comp _ (Continuous.prodMk_right 1)
    filter_upwards [h1'.mem_nhds (one_mem _)] with u hu
    exact MonoidHom.mem_ker.1 hu
  · rw [hσ q h1 h2 x]
    show _ = (deltaHalf k _ (leviTwo k _ _ ((leviTwo k a b).symm (leviProj k (two h) q))) : ℂ) •
      κ (TensorProduct.map (σ₀ (blocks k h q).1) ((deltaHalf k _ (leviProj k ψ ⟨_, h2⟩) : ℂ) •
        ρ (leviProj k ψ ⟨_, h2⟩)) x)
    rw [MulEquiv.apply_symm_apply, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, smul_smul,
      Units.val_mul]
end GlobalTheory.SmGL.StagesTwo
