-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.exists_isUnitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:13.763939+00:00
-- url     : https://prove2.me/submissions/c12ffd56-88a8-4031-9d39-0132fcba1c1c

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_BlockReps_hw_dominant
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
import Theorems.hex_7c.hex_ea.Thm_GlobalTheory_UnitaryTrick_exists_embedding
import Theorems.hex_f4.hex_e3.Thm_GlobalTheory_UnitaryTrick_hasModel_dominant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem solution : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsUnitary actW B := by
  intro R S W _ _ _ actW Λ v hL _ hv hg
  obtain ⟨X, _, _, ρ, u, h1, h2, h3, h4, h5⟩ := hasModel_dominant Λ fun a b hab =>
    hw_dominant hL (W := ⊤) (fun _ _ _ _ => Submodule.mem_top) Submodule.mem_top hv hab
  let a₂ : Mat R S →ₗ[ℂ] Module.End ℂ (X → ℂ) := toLin'.toLinearMap ∘ₗ ρ
  have ha : ∀ Z x, a₂ Z x = ρ Z *ᵥ x := fun _ _ => rfl
  have hL₂ : IsKLieAct a₂ := by
    intro Y Z hY hZ
    refine LinearMap.ext fun x => ?_
    simp only [ha, h1 Y Z hY hZ, LinearMap.sub_apply, Module.End.mul_apply, sub_mulVec, mulVec_mulVec]
  obtain ⟨φ, hφ, hφa⟩ := exists_embedding hL hL₂ hv ⟨h3, mem_hw.2 ⟨h4, h5⟩⟩ hg
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => star (φ x) ⬝ᵥ φ y)
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [dotProduct_add]) (fun _ _ _ => by simp [dotProduct_smul]),
    fun x y => ?_, fun x hx => ?_, fun a b hab x y => ?_⟩
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← star_dotProduct]
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    open ComplexOrder in
    exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 fun h => hx (hφ (h.trans φ.map_zero.symm)))).1
  · have hba : sameBlock b a := by cases a <;> cases b <;> simp_all [sameBlock]
    simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [hφa _ (isKC_Eab hab), hφa _ (isKC_Eab hba), ha, ha, star_mulVec, h2, dotProduct_mulVec]
