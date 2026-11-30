-- Prove2me | solution 1 for GlobalTheory.OddFrame.mdiff_det_evM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:18.219768+00:00
-- url     : https://prove2.me/submissions/17500a8d-6672-4b8c-a146-165fbfff2575

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_2d.hex_98.Thm_GlobalTheory_OddFrame_mdiff_slash
import Theorems.hex_b6.hex_87.Thm_GlobalTheory_OddFrame_IsMF_sum
import Theorems.hex_22.hex_c2.Thm_GlobalTheory_OddFrame_IsMF_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution {r : ℕ} (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) {F : Fin r → ℍ → ℂ}
    (hF : ∀ j, MDiff (F j)) : MDiff (fun τ => (evM s w F τ).det) := by
  have he : ∀ i j, MDiff (fun τ => evM s w F τ i j) := fun i j => mdiff_slash (hF j) (w j) (s i)
  have e1 : (fun τ => (evM s w F τ).det) = ∑ σ : Equiv.Perm (Fin r), fun τ =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, evM s w F τ (σ i) i := by
    funext τ
    rw [Matrix.det_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [e1]
  refine MDifferentiable.sum fun σ _ => ?_
  refine mdifferentiable_const.mul ?_
  have e2 : (fun τ => ∏ i, evM s w F τ (σ i) i) = ∏ i, fun τ => evM s w F τ (σ i) i := by
    funext τ
    rw [Finset.prod_apply]
  rw [e2]
  exact MDifferentiable.prod fun i _ => he (σ i) i
end GlobalTheory.OddFrame
