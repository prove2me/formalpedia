-- Prove2me | solution 1 for GlobalTheory.T.highest_weight_tensor_root_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:09:57.591722+00:00
-- url     : https://prove2.me/submissions/ce0f57bc-8ba3-49c2-a262-a5892ef9b14b

import Mathlib
import Definitions.hex_55.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightTensorRootShift
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightTensorRootShiftStatement
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_BlockReps_gen_irred
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_63.hex_84.Thm_GlobalTheory_SteepMult_adP_Eab_diag
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SteepMult_tAct_apply
import Theorems.hex_10.hex_86.Thm_GlobalTheory_TensorHW_exists_dual
import Theorems.hex_64.hex_24.Thm_GlobalTheory_TensorHW_ker_bot
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult
theorem hw_tensor_one : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∀ (ν : Ix R S → ℚ) (y : (Fin 1 → NC R S) → W), IsHW (tAct 1 actW) ν y →
      ∃ a b, ¬ sameBlock a b ∧ ν = GlobalTheory.RealLift.addRoot Λ a b := by
  intro R S W _ _ _ actW Λ v hL hwts hv hgen ν y hy
  have hirr : ∀ U, KStable actW U → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    rcases GlobalTheory.BlockReps.gen_irred (W := ⊤) hL (fun Z _ w _ => Submodule.mem_top) (fun w _ => hwts w)
      Submodule.mem_top hv U hU (hgen ▸ le_top) with h | h
    · exact Or.inl h
    · exact Or.inr (top_le_iff.1 (hgen ▸ GlobalTheory.BlockReps.gen_le h hU))
  obtain ⟨φ, hφ, h1, h2⟩ := GlobalTheory.TensorHW.exists_dual hL hv hirr
  obtain ⟨hy0, hy⟩ := hy
  rw [GlobalTheory.TensorHW.mem_hw] at hy
  obtain ⟨hyw, hyr⟩ := hy
  have hupd : ∀ (g : Fin 1 → NC R S) (x : NC R S), Function.update g 0 x = fun _ => x := by
    intro g x; funext i; rw [Subsingleton.elim i 0]; simp
  have hex : ∃ x : NC R S, φ (y fun _ => x) ≠ 0 := by
    by_contra hne
    push_neg at hne
    have hall : ∀ g, φ (y g) = 0 := fun g => by
      have : g = fun _ => g 0 := by funext i; rw [Subsingleton.elim i 0]
      rw [this]; exact hne _
    have hbot := GlobalTheory.TensorHW.ker_bot hL hirr φ hφ h1 h2 (Submodule.span ℂ (Set.range y)) ?_ ?_
    · apply hy0
      funext g
      have : y g ∈ Submodule.span ℂ (Set.range y) := Submodule.subset_span ⟨g, rfl⟩
      rw [hbot] at this
      exact this
    · rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact hall g
    · intro a b hab
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      have := congrFun (hyr a b hab) g
      rw [tAct_apply] at this
      simp only [Pi.zero_apply] at this
      show actW (Eab a b) (y g) ∈ Submodule.span ℂ (Set.range y)
      rw [eq_neg_of_add_eq_zero_left this]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  obtain ⟨x, hx⟩ := hex
  refine ⟨x.1.1, x.1.2, x.2, funext fun c => ?_⟩
  have := congrArg φ (congrFun (hyw c) (fun _ => x))
  rw [tAct_apply] at this
  simp only [Fin.sum_univ_one, adP_Eab_diag, hupd, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_add, map_smul, h1, Pi.smul_apply, smul_eq_mul] at this
  have key : ((ν c : ℚ) : ℂ) = ((GlobalTheory.RealLift.addRoot Λ x.1.1 x.1.2 c : ℚ) : ℂ) := by
    apply mul_right_cancel₀ hx
    rw [← this]
    simp only [GlobalTheory.RealLift.addRoot]
    split_ifs <;> push_cast <;> ring
  exact_mod_cast key
end GlobalTheory.SteepMult
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem solution : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∀ (ν : Ix R S → ℚ) (y : (Fin 1 → NC R S) → W), IsHW (tAct 1 actW) ν y →
      ∃ a b, ¬ sameBlock a b ∧ ν = GlobalTheory.RealLift.addRoot Λ a b := by
  first | exact @GlobalTheory.SteepMult.hw_tensor_one | exact GlobalTheory.SteepMult.hw_tensor_one | (intros; apply GlobalTheory.SteepMult.hw_tensor_one <;> assumption)
