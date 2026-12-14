-- Prove2me | solution 1 for DepthOneCSS.eq_15_16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:19:11.078755+00:00
-- url     : https://prove2.me/submissions/ca8e0902-d559-4eaa-8e31-38917f74fdf2

import Mathlib
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

open Finset Matrix DepthOneCSS

private theorem binary_cancel {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (x : A) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

section
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

private theorem inv_pair (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matE M N)ᵀ * matEinvT M N = 1 := by
  simp only [matE, matEinvT, fromBlocks_transpose, transpose_add, transpose_one,
    transpose_mul, fromBlocks_multiply]
  rw [← fromBlocks_one]
  congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, binary_cancel,
    add_comm, ← add_assoc]

private theorem logical_image (S : CSSCode σ) (K : CSSCode κ)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (z : BVec σ) (hz : z ∈ S.LZ) :
    zImage M z ∈ (coupledCode S K M N).LZ := by
  have he : matEinvT M N *ᵥ joinVec z (0 : BVec κ) = zImage M z := by
    rw [matEinvT, fromBlocks_mulVec]
    change joinVec ((1 : Matrix σ σ (ZMod 2)) *ᵥ z + Nᵀ *ᵥ (0 : BVec κ))
      (Mᵀ *ᵥ z + (1 + Mᵀ * Nᵀ) *ᵥ (0 : BVec κ)) = _
    simp [zImage, mulVec_zero]
  have hp := inv_pair M N
  have hf (v : BVec (σ ⊕ κ)) : (matE M N)ᵀ *ᵥ (matEinvT M N *ᵥ v) = v := by
    rw [mulVec_mulVec, hp, one_mulVec]
  have hz' : z ∈ perp S.SX ∧ z ∉ S.SZ := hz
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp ha
    have hv' : seedPart v ∈ S.SX := hv.1
    have hh : seedPart v ⬝ᵥ z = 0 := hz'.1 _ hv'
    change (matE M N *ᵥ v) ⬝ᵥ zImage M z = 0
    rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose (matE M N),
      vecMul_transpose, ← he, hf, dotProduct_comm]
    simpa [dotProduct, Fintype.sum_sum_type, joinVec, seedPart] using hh
  · intro hm
    obtain ⟨v, hv, hvz⟩ := Submodule.mem_map.mp hm
    change matEinvT M N *ᵥ v = zImage M z at hvz
    rw [← he] at hvz
    have hv' := congrArg (fun x => (matE M N)ᵀ *ᵥ x) hvz
    simp only [hf] at hv'
    subst v
    exact hz'.2 hv.1

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a

omit [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem kernel_count (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (q : κ) :
    zImage M z (Sum.inr q) =
      ((univ.filter fun i => z i ≠ 0 ∧ M i q = 1).card : ZMod 2) := by
  change (Mᵀ *ᵥ z) q = _
  have hc : (∑ _i ∈ univ.filter (fun i => z i ≠ 0 ∧ M i q = 1), (1 : ZMod 2)) =
      ((univ.filter fun i => z i ≠ 0 ∧ M i q = 1).card : ZMod 2) := by simp
  rw [Matrix.mulVec_apply_eq_sum, ← hc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_cases (z i) with h | h <;>
    rcases bit_cases (M i q) with g | g <;> simp [h, g]

private theorem support_image (M : Matrix σ κ (ZMod 2)) (z : BVec σ)
    (x : σ ⊕ κ) (hx : zImage M z x ≠ 0) :
    ∃ i, z i ≠ 0 ∧ x ∈ setF M i := by
  cases x with
  | inl i => exact ⟨i, hx, by simp [setF]⟩
  | inr q =>
    rw [kernel_count] at hx
    obtain ⟨i, hi⟩ : (univ.filter fun i => z i ≠ 0 ∧ M i q = 1).Nonempty := by
      apply Finset.card_pos.mp
      by_contra hn
      have hz : (univ.filter fun i => z i ≠ 0 ∧ M i q = 1).card = 0 := by omega
      exact hx (by simp [hz])
    have h := (Finset.mem_filter.mp hi).2
    exact ⟨i, h.1, by simp [setF, h.2]⟩

private theorem image_sum (M : Matrix σ κ (ZMod 2)) (z : BVec σ) :
    zImage M z = ∑ i, z i • ind (setF M i) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases x with
  | inl j =>
    change z j = _
    simp [ind, setF, mul_ite, eq_comm (a := j)]
  | inr q =>
    change (Mᵀ *ᵥ z) q = _
    rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases bit_cases (M i q) with h | h <;> simp [ind, setF, h]

private theorem z_phase (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    (z : BVec σ) :
    opW M N * pauliZ (inlVec z : BVec (σ ⊕ κ)) * (opW M N)ᴴ =
      pauliZ (zImage M z) := by
  classical
  let f := uMap M ∘ vMap N
  have hu : Function.Involutive (uMap M : BVec (σ ⊕ κ) → _) := by
    intro x
    funext j
    cases j with
    | inl i =>
      change (seedPart x i + (M *ᵥ kernelPart x) i) +
        (M *ᵥ kernelPart x) i = seedPart x i
      rw [add_assoc, binary_cancel, add_zero]
    | inr q => rfl
  have hv : Function.Involutive (vMap N : BVec (σ ⊕ κ) → _) := by
    intro x
    funext j
    cases j with
    | inl i => rfl
    | inr q =>
      change (kernelPart x q + (N *ᵥ seedPart x) q) +
        (N *ᵥ seedPart x) q = kernelPart x q
      rw [add_assoc, binary_cancel, add_zero]
  have hf : Function.Bijective f := hu.bijective.comp hv.bijective
  have hW : opW M N = permOp f := by
    ext x y
    simp [f, opW, opU, opV, permOp, Matrix.mul_apply, mul_ite]
  have hdot (y : BVec (σ ⊕ κ)) :
      (inlVec z : BVec (σ ⊕ κ)) ⬝ᵥ y = zImage M z ⬝ᵥ f y := by
    have hsplit (a : BVec σ) (b : BVec κ) (x : BVec (σ ⊕ κ)) :
        joinVec a b ⬝ᵥ x = a ⬝ᵥ seedPart x + b ⬝ᵥ kernelPart x := by
      simp [dotProduct, Fintype.sum_sum_type, joinVec, seedPart, kernelPart]
    rw [inlVec, zImage, hsplit, hsplit, zero_dotProduct, add_zero]
    let u := kernelPart (vMap N y)
    change z ⬝ᵥ seedPart y = z ⬝ᵥ (seedPart y + M *ᵥ u) + (Mᵀ *ᵥ z) ⬝ᵥ u
    have hm : z ᵥ* M = Mᵀ *ᵥ z := by
      simpa only [transpose_transpose] using vecMul_transpose Mᵀ z
    rw [dotProduct_add, dotProduct_mulVec, hm, add_assoc, binary_cancel, add_zero]
  rw [hW]
  ext x y
  obtain ⟨x', rfl⟩ := hf.surjective x
  obtain ⟨y', rfl⟩ := hf.surjective y
  rw [Matrix.mul_apply]
  simp only [pauliZ, Matrix.mul_diagonal, Matrix.conjTranspose_apply, permOp,
    Matrix.of_apply, hf.injective.eq_iff, apply_ite star, star_one, star_zero, mul_ite,
    mul_zero, mul_one, ite_mul, one_mul, zero_mul, Matrix.diagonal_apply]
  simp [hdot, eq_comm (a := y')]
  split_ifs with h
  · rw [h]
  · rfl

end

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (_hS : S.IsValid) (_hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ z : BVec σ, zImage M z = ∑ i, z i • ind (setF M i)) ∧
    (∀ z ∈ S.LZ, opW M N * pauliZ (inlVec z : BVec (σ ⊕ κ)) * (opW M N)ᴴ = pauliZ (zImage M z)) ∧
    (∀ z ∈ S.LZ, zImage M z ∈ (coupledCode S K M N).LZ ∧
      (∀ x, zImage M z x ≠ 0 → ∃ i, z i ≠ 0 ∧ x ∈ setF M i) ∧
      (∀ q : κ, zImage M z (Sum.inr q) ≠ 0 ↔ Odd (univ.filter fun i => z i ≠ 0 ∧ M i q = 1).card)) ∧
    (coupledCode S K M N).dZ ≤ ⨅ z ∈ S.LZ, ((∑ i ∈ supp z, setFCard M i : ℕ) : ℕ∞) ∧
    ∀ ℓ : ℕ, 0 < ℓ → (∀ i, setFCard M i ≤ ℓ) →
      (⨅ z ∈ S.LZ, ((∑ i ∈ supp z, setFCard M i : ℕ) : ℕ∞)) ≤ (ℓ : ℕ∞) * S.dZ := by
  classical
  refine ⟨image_sum M, fun z _ => z_phase M N z, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨logical_image S K M N z hz, support_image M z, fun q => ?_⟩
    rw [kernel_count, ne_eq, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
  · refine le_iInf fun z => le_iInf fun hz => ?_
    refine (iInf_le_of_le (zImage M z) (iInf_le _ (logical_image S K M N z hz))).trans ?_
    have h : supp (zImage M z) ⊆ (supp z).biUnion (setF M) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := support_image M z x (by simpa [supp] using hx)
      exact Finset.mem_biUnion.mpr ⟨i, by simp [supp, hi], hxi⟩
    exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le
  · intro ℓ hℓ hf
    have hn : (ℓ : ℕ∞) ≠ 0 := by exact_mod_cast hℓ.ne'
    simp only [CSSCode.dZ, ENat.mul_iInf_of_ne hn]
    refine le_iInf fun z => le_iInf fun hz => ?_
    refine (iInf_le_of_le z (iInf_le _ hz)).trans ?_
    have h : (∑ i ∈ supp z, setFCard M i) ≤ ℓ * wt z := by
      calc
        _ ≤ ∑ _i ∈ supp z, ℓ := Finset.sum_le_sum fun i _ => hf i
        _ = _ := by simp [wt, Nat.mul_comm]
    exact_mod_cast h
