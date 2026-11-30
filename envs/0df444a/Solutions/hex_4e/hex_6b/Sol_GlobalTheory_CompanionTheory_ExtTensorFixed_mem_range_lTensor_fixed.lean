-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ExtTensorFixed.mem_range_lTensor_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T12:47:11.507963+00:00
-- url     : https://prove2.me/submissions/261a1dfc-f7b9-47ff-83c5-e313fc1c79d4

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_8e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalFixedTensor
import Theorems.hex_61.hex_52.Thm_GlobalTheory_CompanionTheory_ExtTensorFixed_mem_fixed_iff
import Theorems.hex_49.hex_7f.Thm_GlobalTheory_CompanionTheory_ExtTensorFixed_coord_lTensor
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExtTensorFixed
variable {G H V W X ι : Type} [DecidableEq ι] [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
namespace GlobalTheory.CompanionTheory.ExtTensorFixed
theorem _root_.solution (σ : Representation ℂ G W) (K : Subgroup G) (y : X ⊗[ℂ] W)
    (hy : ∀ k : K, (σ (k : G)).lTensor X y = y) :
    y ∈ LinearMap.range ((fixed σ K).subtype.lTensor X) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ X
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := W) b
  have hc : ∀ i, e y i ∈ fixed σ K := fun i => (mem_fixed_iff σ K _).2 fun k => by
    have h := coord_lTensor b (σ (k : G)) y i
    rw [hy k] at h
    exact h.symm
  have hy' : y = (e y).sum fun i n => b i ⊗ₜ[ℂ] n := by
    have h : e.symm (e y) = _ := TensorProduct.equivFinsuppOfBasisLeft_symm_apply b (e y)
    exact (e.symm_apply_apply y).symm.trans h
  rw [hy']
  refine Submodule.sum_mem _ fun i _ => ⟨b i ⊗ₜ[ℂ] (⟨e y i, hc i⟩ : fixed σ K), ?_⟩
  simp
end GlobalTheory.CompanionTheory.ExtTensorFixed
