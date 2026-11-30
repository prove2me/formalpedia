-- Prove2me | solution 1 for Formalism.L2.Col.glm_lamGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:32:49.385104+00:00
-- url     : https://prove2.me/submissions/785adbca-0057-4ed7-a319-1fefa8a5d63a

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Theorems.hex_d8.hex_29.Thm_Formalism_L2_Col_glmPsi_apply
import Theorems.hex_ec.hex_0a.Thm_Formalism_L2_Col_glmChi_apply
import Theorems.hex_07.hex_90.Thm_Formalism_L2_Col_glm_blkDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
variable {κ k' K : Type} [CommRing κ] [Field k'] [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {a t j skip : ℕ} (S : Finset ℕ)
    (ht : 0 < t) (hn : a + j * t ≤ n) (hS : ∀ x, x + 1 < a → (x ∈ S ↔ x + 1 ≠ skip))
    (M : ↥(uniUT n κ a (List.replicate j t))) :
    σ₀ ((lamGen ψ χ n a (List.replicate j t) S M : Kˣ) : K) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) a t j skip ((M.1 : Matrix (Fin n) (Fin n) κ).map e) := by
  have hsum : e (supSum a S (M.1 : Matrix (Fin n) (Fin n) κ)) =
      ∑ x : Fin n, ∑ y : Fin n, if (x : ℕ) + 1 = y ∧ (y : ℕ) < a ∧ (y : ℕ) ≠ skip then
        ((M.1 : Matrix (Fin n) (Fin n) κ).map e) x y else 0 := by
    unfold supSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : ((x : ℕ) + 1 = y ∧ (y : ℕ) < a ∧ (x : ℕ) ∈ S) ↔ ((x : ℕ) + 1 = y ∧ (y : ℕ) < a ∧ (y : ℕ) ≠ skip) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by rw [← h1]; exact (hS x (by omega)).1 h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, (hS x (by omega)).2 (by rw [h1]; exact h3)⟩
    rw [apply_ite e, map_zero, Matrix.map_apply]
    exact if_congr hc rfl rfl
  have hM : ∀ i ∈ Finset.range j, σ₀ (((χ i) (blkDet n κ (coarse a (List.replicate j t)) (i + 1)
      (Subgroup.inclusion (uniUT_le_blockUT n κ a (List.replicate j t)) M)) : Kˣ) : K) =
      glmChi e σ₀ (χ i) (Formalism.L2.Forms.blkMat a t i ((M.1 : Matrix (Fin n) (Fin n) κ).map e)).det := by
    intro i hi
    have h1 := glm_blkDet e ht (Finset.mem_range.1 hi) hn
      (Subgroup.inclusion (uniUT_le_blockUT n κ a (List.replicate j t)) M)
    have h2 := glmChi_apply e σ₀ (χ i) (blkDet n κ (coarse a (List.replicate j t)) (i + 1)
      (Subgroup.inclusion (uniUT_le_blockUT n κ a (List.replicate j t)) M))
    rw [h1] at h2
    exact h2.symm
  have hsup : ((supChar ψ n a (List.replicate j t) S M : Kˣ) : K) = ψ (supSum a S (M.1 : Matrix (Fin n) (Fin n) κ)) := rfl
  have hdet : ((detChar χ n a (List.replicate j t)
      (Subgroup.inclusion (uniUT_le_blockUT n κ a (List.replicate j t)) M) : Kˣ) : K) =
      ∏ i ∈ Finset.range j, (((χ i) (blkDet n κ (coarse a (List.replicate j t)) (i + 1)
        (Subgroup.inclusion (uniUT_le_blockUT n κ a (List.replicate j t)) M)) : Kˣ) : K) := by
    unfold detChar
    rw [MonoidHom.finset_prod_apply, Units.coe_prod, List.length_replicate]
    rfl
  have hL : ((lamGen ψ χ n a (List.replicate j t) S M : Kˣ) : K) =
      ((supChar ψ n a (List.replicate j t) S M : Kˣ) : K) *
        ((detChar χ n a (List.replicate j t)
          (Subgroup.inclusion (uniUT_le_blockUT n κ a (List.replicate j t)) M) : Kˣ) : K) := rfl
  rw [hL, hsup, hdet, map_mul, map_prod]
  unfold Formalism.L2.Forms.lamJ
  congr 1
  · rw [← glmPsi_apply e σ₀ ψ, hsum]
  · exact Finset.prod_congr rfl hM
end Formalism.L2.Col
