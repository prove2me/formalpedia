-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RiemannForm.exists_mulVec_eq_of_orthogonal_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:05.263151+00:00
-- url     : https://prove2.me/submissions/406c4a7c-c7de-4179-baeb-e02dd5bff4c5

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_CompanionTheory_RiemannForm_dot_mulVec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm
namespace GlobalTheory.CompanionTheory.RiemannForm
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (hA : Aᵀ = A)
    (y : Fin g → ℝ) (hy : ∀ m, A *ᵥ m = 0 → y ⬝ᵥ m = 0) : ∃ w, A *ᵥ w = y := by
  by_contra hne
  have hnot : y ∉ LinearMap.range A.mulVecLin := by
    rintro ⟨w, hw⟩
    exact hne ⟨w, by simpa using hw⟩
  obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem hnot
  let m : Fin g → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
  have hφm : ∀ x, φ x = m ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp only [dotProduct, smul_eq_mul, m]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hAm : A *ᵥ m = 0 := by
    apply dotProduct_eq_zero_iff.1 ?_
    intro w
    rw [← dot_mulVec_symm A hA, ← hφm]
    exact hφ ⟨w, by simp⟩
  exact hφy (by rw [hφm, dotProduct_comm]; exact hy m hAm)
end GlobalTheory.CompanionTheory.RiemannForm
