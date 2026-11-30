-- Prove2me | solution 1 for P2M_GlobalTheory_ParahoricVec_exists_parahoricVec_prod__detRep_c0a4a90eaa49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:02.562127+00:00
-- url     : https://prove2.me/submissions/8c679b7f-b586-468a-bd5c-65c83b0882ce

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Theorems.hex_69.hex_07.Thm_GlobalTheory_ParahoricVec_exists_biequivariant
import Theorems.hex_1c.hex_c8.Thm_GlobalTheory_ParahoricVec_leftChar_eq_lam
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_ParahoricVec_act_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_StepData_exists_diag_blocks
import Theorems.hex_d2.hex_9a.Thm_GlobalTheory_StepData_isOpen_KOne
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_StepData_mem_KOne
import Theorems.hex_b1.hex_4a.Thm_GlobalTheory_StepData_mem_parahoric
import Theorems.hex_58.hex_d0.Thm_GlobalTheory_StepData_parahoric_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))
namespace GlobalTheory.ParahoricVec
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (χ : kˣ →* ℂˣ), IsSmoothChar χ → IsTame χ → ∃ v, v ≠ 0 ∧ IsParahoricVec χ (prod₂ (detRep (Fin r) (1 : kˣ →* ℂˣ)) (detRep (Fin t) χ)) v := by
  intro k _ _ _ _ r t χ _ hχ
  obtain ⟨f, f1, fl, fr⟩ := exists_biequivariant (parab k (two (stdSum (rfl : r + t = r + t)))) (lev r t χ hχ).J
    (leftChar r t χ) (lev r t χ hχ).lam (leftChar_eq_lam χ hχ)
  have hK : ∀ g ∈ KOne k (Fin (r + t)), ∃ hg : g ∈ (lev r t χ hχ).J, (lev r t χ hχ).lam ⟨g, hg⟩ = 1 := by
    intro g hg
    have h1 : (reGL (stdSum (rfl : r + t = r + t))).symm g ∈ KOne k (Fin r ⊕ Fin t) := by
      rw [mem_KOne] at hg ⊢
      intro a b
      have := hg (stdSum rfl a) (stdSum rfl b)
      simpa [reGL_symm_val, Matrix.one_apply] using this
    exact ⟨(parahoric (Fin r) (Fin t) χ hχ).KOne_le h1, (parahoric (Fin r) (Fin t) χ hχ).lam_eq_one _ h1⟩
  have hnat : ∀ i : Fin t, stdSum (rfl : r + t = r + t) (Sum.inr i) = Fin.natAdd r i := fun i => Fin.ext (by simp)
  have hcast : ∀ i : Fin r, stdSum (rfl : r + t = r + t) (Sum.inl i) = Fin.castAdd t i := fun i => Fin.ext (by simp)
  let F : GL (Fin (r + t)) k → ℂ ⊗[ℂ] ℂ := fun g => f g • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
  have h11 : ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ≠ 0 := fun h => by
    have := congrArg (TensorProduct.lid ℂ ℂ) h
    simp at this
  refine ⟨⟨⟨F, fun p g => ?_⟩, ?_⟩, ?_, ?_⟩
  · show f ((p : GL (Fin (r + t)) k) * g) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
      ((twist ((extTensor (detRep (Fin r) (1 : kˣ →* ℂˣ)) (detRep (Fin t) χ)).comp
        (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom) (deltaHalf k (Two (Fin r) (Fin t)))).comp
      (leviProj k (two (stdSum (rfl : r + t = r + t))))) p (f g • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)))
    rw [map_smul, act_one, fl, smul_smul, mul_comm]
  · refine mem_smoothPart_of_nhds (Filter.mem_of_superset (isOpen_KOne.mem_nhds (one_mem _)) fun u hu => ?_)
    obtain ⟨hg, hl⟩ := hK u hu
    apply Subtype.ext
    funext x
    show f (x * u) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = f x • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    have := fr x ⟨u, hg⟩
    rw [hl] at this
    simp only [Units.val_one, mul_one] at this
    rw [this]
  · intro h
    have h1 : F 1 = 0 := congrArg (fun v => v.1.1 1) h
    simp only [F, f1, one_smul] at h1
    exact h11 h1
  · intro h hh hC u hu
    have hK' : (reGL (stdSum (rfl : r + t = r + t))).symm h ∈ KO k (Fin r ⊕ Fin t) := by
      obtain ⟨a1, a2⟩ := mem_KO.1 hh
      refine mem_KO.2 ⟨fun a b => a1 _ _, ?_⟩
      rw [← map_inv]
      exact fun a b => a2 _ _
    have hC' : MaxM ((reGL (stdSum (rfl : r + t = r + t))).symm h).val.toBlocks₂₁ := by
      intro a b
      have := hC a b
      rw [← hnat, ← hcast] at this
      exact this
    have hj0 : (reGL (stdSum (rfl : r + t = r + t))).symm h ∈ (parahoric (Fin r) (Fin t) χ hχ).J :=
      mem_parahoric.2 ⟨hK', hC'⟩
    have hj : h ∈ (lev r t χ hχ).J := hj0
    obtain ⟨-, D, -, hDv⟩ := exists_diag_blocks hK' hC'
    have hl : (lev r t χ hχ).lam ⟨h, hj⟩ = χ u := by
      have hu' : GeneralLinearGroup.det D = u := by
        apply Units.ext
        rw [GeneralLinearGroup.val_det_apply, hDv, hu]
        congr 1
      rw [← hu']
      exact parahoric_lam (⟨_, hj0⟩ : (parahoric (Fin r) (Fin t) χ hχ).J) D hDv
    apply Subtype.ext
    apply Subtype.ext
    funext x
    show f (x * h) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (χ u : ℂ) • f x • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    have := fr x ⟨h, hj⟩
    rw [hl] at this
    rw [this, smul_smul, mul_comm]
end GlobalTheory.ParahoricVec
