-- Prove2me | solution 1 for GlobalTheory.SymChain.exists_symData_of_unif_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:55:06.205103+00:00
-- url     : https://prove2.me/submissions/4afeb6c7-6452-463b-816e-3ba0ad32761d

import Mathlib
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_0a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIterated
import Definitions.hex_38.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainOneCouplingCosetOfPattern
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_86.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSymDataOfUnifCongr
import Theorems.hex_6b.hex_35.Thm_GlobalTheory_SymChain_UnifChange_Near_J_eq
import Theorems.hex_4b.hex_65.Thm_GlobalTheory_SymChain_UnifChange_Near_stabLat_eq
import Theorems.hex_1f.hex_15.Thm_GlobalTheory_SymChain_UnifChange_near_refl
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_SymChain_UnifChange_near_typeFrame
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_SymChain_UnifChange_isUnif_of_near
import Theorems.hex_1a.hex_4d.Thm_GlobalTheory_SymChain_UnifChange_inv_sub_inv_mem
import Theorems.hex_c7.hex_9f.Thm_GlobalTheory_SymChain_UnifChange_isSymLevel_of_near
import Theorems.hex_81.hex_05.Thm_GlobalTheory_SymChain_UnifChange_transport_iterPhi
import Theorems.hex_b2.hex_23.Thm_GlobalTheory_SymChain_oneCoupling
import Theorems.hex_d2.hex_e6.Thm_GlobalTheory_SymChain_pattern_iter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
noncomputable section
open GlobalTheory GlobalTheory.SymChain
open UnifChange
namespace GlobalTheory.SymChain
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] {s κ : ℕ} (S : SymData k s κ) (ϖ' : kˣ), valuation k ((ϖ' : k) - (S.ϖ : k)) < valuation k (S.ϖ : k) → ∃ S' : SymData k s κ, S'.ϖ = ϖ' ∧ S'.ψ = S.ψ ∧ S'.ρ = S.ρ ∧ S'.P = S.P ∧ S'.μ = S.μ ∧ ∀ (τ : ℕ) (ν : Measure k), (∀ j c h, (S'.T (Fin τ)).Phi j c h = (S.T (Fin τ)).Phi j c h) ∧ (∀ j c h, (S'.T (Fin τ)).entry S'.ψ ν j c h 1 1 = (S.T (Fin τ)).entry S.ψ ν j c h 1 1) ∧ (∀ x₀, (S'.T (Fin τ)).Psi 1 x₀ (S'.y0 (Fin τ)) = (S.T (Fin τ)).Psi 1 x₀ (S.y0 (Fin τ))) ∧ (S'.T (Fin τ)).xiTop (box _ (1 : kˣ)) S'.ψ ν (-1) (Submodule.Quotient.mk (S'.y0 (Fin τ))) = (S.T (Fin τ)).xiTop (box _ (1 : kˣ)) S.ψ ν (-1) (Submodule.Quotient.mk (S.y0 (Fin τ))) := by
  intro k _ _ _ _ _ _ s κ S ϖ' h
  let S' : SymData k s κ :=
    { S with ϖ := ϖ', unif := isUnif_of_near S.unif h, sym := isSymLevel_of_near S.cond S.unif h S.sym }
  refine ⟨S', rfl, rfl, rfl, rfl, rfl, fun τ ν => ?_⟩
  have hPhi : ∀ j c H, (S'.T (Fin τ)).Phi j c H = (S.T (Fin τ)).Phi j c H := fun j c H =>
    transport_iterPhi S.P S.μ S.tame j (near_typeFrame h _) (near_typeFrame h _)
  have hTop : (S'.T (Fin τ)).PhiTop = (S.T (Fin τ)).PhiTop :=
    transport_iterPhi S.P S.μ S.tame (s + 1) (near_refl _) (near_typeFrame h _)
  have hJ : ∀ j c H, ((S'.T (Fin τ)).lev j c H).J = ((S.T (Fin τ)).lev j c H).J := fun j c H =>
    (near_typeFrame h _).J_eq _
  have hB : ∀ j c (H : j + c = s + 1), stabLat ((S'.T (Fin τ)).bas j c H) = stabLat ((S.T (Fin τ)).bas j c H) := fun j c H =>
    (near_typeFrame h (stdOrd (Fin κ) (Fin τ) j c H)).stabLat_eq
  have hy : S'.y0 (Fin τ) - S.y0 (Fin τ) ∈ box (XIx (Fin κ) (Fin τ) (s + 1)) (1 : kˣ) := by
    intro i
    unfold SymData.y0
    rw [← Pi.single_sub, Pi.single_apply]
    split_ifs
    · simpa using inv_sub_inv_mem S.unif h
    · simp
  refine ⟨hPhi, fun j c H => ?_, fun x₀ => ?_, ?_⟩
  · unfold Chain.entry xi volNat
    rw [hPhi, hJ, hB]
    rfl
  · have := (oneCoupling k s κ S (Fin τ) (pattern_iter k s κ S (Fin τ))).2.1 x₀ _ hy
    rw [← this]
    unfold Chain.Psi
    rw [hPhi]
    rfl
  · unfold Chain.xiTop
    rw [hTop, (Submodule.Quotient.eq _).2 hy]
end GlobalTheory.SymChain
