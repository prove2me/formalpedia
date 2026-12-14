-- Prove2me | solution 1 for DepthOneCSS.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:52:23.909236+00:00
-- url     : https://prove2.me/submissions/063390bf-f6b3-4258-b631-9043c8e73166

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_6c9b7341

lemma vec_add_add_self {τ : Type*} (s w : τ → ZMod 2) : s + w + w = s := by
  funext j
  simp only [Pi.add_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma joinVec_parts {σ κ : Type*} (x : BVec (σ ⊕ κ)) :
    joinVec (seedPart x) (kernelPart x) = x := by
  funext j
  cases j <;> rfl

lemma uMap_uMap {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) : uMap M (uMap M x) = x := by
  have h1 : seedPart (uMap M x) = seedPart x + M *ᵥ kernelPart x := rfl
  have h2 : kernelPart (uMap M x) = kernelPart x := rfl
  rw [uMap, h1, h2, vec_add_add_self, joinVec_parts]

lemma vMap_vMap {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (N : Matrix κ σ (ZMod 2)) (x : BVec (σ ⊕ κ)) : vMap N (vMap N x) = x := by
  have h1 : seedPart (vMap N x) = seedPart x := rfl
  have h2 : kernelPart (vMap N x) = kernelPart x + N *ᵥ seedPart x := rfl
  rw [vMap, h1, h2, vec_add_add_self, joinVec_parts]

def wEquiv {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    BVec (σ ⊕ κ) ≃ BVec (σ ⊕ κ) where
  toFun := uMap M ∘ vMap N
  invFun := vMap N ∘ uMap M
  left_inv x := by simp [uMap_uMap, vMap_vMap]
  right_inv x := by simp [uMap_uMap, vMap_vMap]

lemma permOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : BVec ι → BVec ι) :
    permOp f * permOp g = permOp (f ∘ g) := by
  ext x y
  simp [Matrix.mul_apply, permOp]

lemma conj_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (e : BVec ι ≃ BVec ι)
    (d : BVec ι → ℂ) :
    permOp (⇑e) * Matrix.diagonal d * (permOp (⇑e))ᴴ = Matrix.diagonal (d ∘ e.symm) := by
  ext x y
  simp only [Matrix.mul_apply, permOp, Matrix.diagonal, Matrix.conjTranspose_apply,
    Matrix.of_apply, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy, Ne.symm hxy]

lemma inl_dot {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (i : σ) (z : BVec (σ ⊕ κ)) :
    (inlVec (Pi.single i 1) : BVec (σ ⊕ κ)) ⬝ᵥ z = z (Sum.inl i) := by
  simp [inlVec, joinVec, dotProduct, Pi.single_apply]

lemma ind_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Finset ι) (x : BVec ι) :
    ind L ⬝ᵥ x = ∑ j ∈ L, x j := by
  simp [ind, dotProduct, ite_mul, Finset.sum_ite_mem]

lemma setF_sum {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) (i : σ) (x : BVec (σ ⊕ κ)) :
    ∑ j ∈ setF M i, x j = x (Sum.inl i) + (M *ᵥ kernelPart x) i := by
  unfold setF
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  rw [Finset.sum_filter]
  simp only [mulVec, dotProduct, kernelPart]
  apply Finset.sum_congr rfl
  intro q _
  have : ∀ a b : ZMod 2, (if a = 1 then b else 0) = a * b := by decide
  exact this _ _

lemma key {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (i : σ) (z : BVec (σ ⊕ κ)) :
    ind (setF M i) ⬝ᵥ (wEquiv M N z) = (inlVec (Pi.single i 1) : BVec (σ ⊕ κ)) ⬝ᵥ z := by
  rw [ind_dot, setF_sum, inl_dot]
  show (uMap M (vMap N z)) (Sum.inl i) + (M *ᵥ kernelPart (uMap M (vMap N z))) i
    = z (Sum.inl i)
  have h1 : (uMap M (vMap N z)) (Sum.inl i) =
      seedPart z i + (M *ᵥ (kernelPart z + N *ᵥ seedPart z)) i := rfl
  have h2 : kernelPart (uMap M (vMap N z)) = kernelPart z + N *ᵥ seedPart z := rfl
  rw [h1, h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rfl

end P2M_6c9b7341

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (i : σ) :
    opW M N * pauliZ (inlVec (Pi.single i 1) : BVec (σ ⊕ κ)) * (opW M N)ᴴ =
      pauliZ (ind (setF M i)) := by
  have hW : opW M N = permOp ⇑(P2M_6c9b7341.wEquiv M N) := by
    unfold opW opU opV
    rw [P2M_6c9b7341.permOp_mul]
    rfl
  rw [hW, pauliZ, P2M_6c9b7341.conj_diag, pauliZ]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [← P2M_6c9b7341.key M N i ((P2M_6c9b7341.wEquiv M N).symm x), Equiv.apply_symm_apply]
