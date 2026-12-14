-- Prove2me | solution 1 for DepthOneCSS.eq_19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:16:21.692622+00:00
-- url     : https://prove2.me/submissions/d4bff9dd-2149-4006-9215-70a1dbe175a4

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

private theorem image_support (M : Matrix σ κ (ZMod 2)) (z : BVec σ)
    (x : σ ⊕ κ) (hx : zImage M z x ≠ 0) : ∃ i ∈ supp z, x ∈ setF M i := by
  classical
  cases x with
  | inl i =>
    change z i ≠ 0 at hx
    exact ⟨i, by simpa [supp] using hx, by simp [setF]⟩
  | inr q =>
    change (Mᵀ *ᵥ z) q ≠ 0 at hx
    by_contra h
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    by_cases hz : z i = 0
    · simp [hz]
    · have hM : M i q = 0 := by
        by_contra hm
        have hi : M i q = 1 := by
          have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          exact (hcases _).resolve_left hm
        exact h ⟨i, by simp [supp, hz], by simp [setF, hi]⟩
      simp [hM]

private theorem partition_bound (S : CSSCode σ) (K : CSSCode κ)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    {β : Type*} [DecidableEq β] (B : σ ⊕ κ → β)
    (hB : ∀ i, ∀ x ∈ setF M i, B x = B (Sum.inl i)) :
    (coupledCode S K M N).partDist B ≤ S.dZ := by
  classical
  refine le_iInf fun z => le_iInf fun hz => ?_
  have hlog := logical_image S K M N z hz
  have hpair : (coupledCode S K M N).IsNontrivialLogical 0 (zImage M z) :=
    ⟨Submodule.zero_mem _, hlog.1, fun h => hlog.2 h.2⟩
  refine (iInf_le_of_le (0, zImage M z) (iInf_le _ hpair)).trans ?_
  change (↑((pauliSupp 0 (zImage M z)).image B).card : ℕ∞) ≤ ↑(supp z).card
  have hsub : (pauliSupp 0 (zImage M z)).image B ⊆ (supp z).image (B ∘ Sum.inl) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hx' : zImage M z x ≠ 0 := by simpa [pauliSupp] using hx
    obtain ⟨i, hi, hxi⟩ := image_support M z x hx'
    exact Finset.mem_image.mpr ⟨i, hi, (hB i x hxi).symm⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

end

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (_hS : S.IsValid) (_hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ (β : Type) [DecidableEq β] (B : σ ⊕ κ → β),
      (∀ i, ∀ x ∈ setF M i, B x = B (Sum.inl i)) →
        (coupledCode S K M N).partDist B ≤ S.dZ) ∧
    (∀ (J : Type) [Fintype J] [DecidableEq J] (G : J → Finset σ),
      (∀ i, ∃ j, i ∈ G j) → (∀ j j', j ≠ j' → Disjoint (G j) (G j')) →
      (∀ j j' i i', i ∈ G j → i' ∈ G j' → (setF M i ∩ setF M i').Nonempty → j = j') →
        (coupledCode S K M N).partDist
          (open Classical in fun x : σ ⊕ κ =>
            if h : ∃ j, x ∈ (G j).biUnion (setF M) then (Sum.inl h.choose : J ⊕ (σ ⊕ κ))
            else Sum.inr x) ≤ S.dZ) ∧
    (SetsDisjoint M → (coupledCode S K M N).partDist (partitionF M) ≤ S.dZ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β _ B hB
    exact partition_bound S K M N B hB
  · intro J _ _ G hcover _ hmeet
    apply partition_bound
    intro i x hx
    have hi : Sum.inl i ∈ setF M i := by simp [setF]
    obtain ⟨j, hj⟩ := hcover i
    have label (y : σ ⊕ κ) (hy : y ∈ setF M i) :
        (open Classical in
          if h : ∃ k, y ∈ (G k).biUnion (setF M) then (Sum.inl h.choose : J ⊕ (σ ⊕ κ))
          else Sum.inr y) = Sum.inl j := by
      have h : ∃ k, y ∈ (G k).biUnion (setF M) := ⟨j, Finset.mem_biUnion.mpr ⟨i, hj, hy⟩⟩
      rw [dif_pos h]
      obtain ⟨i', hi', hy'⟩ := Finset.mem_biUnion.mp h.choose_spec
      rw [hmeet h.choose j i' i hi' hj ⟨y, Finset.mem_inter.mpr ⟨hy', hy⟩⟩]
    exact (label x hx).trans (label _ hi).symm
  · intro hd
    apply partition_bound
    intro i x hx
    cases x with
    | inl j =>
      have : j = i := by simpa [setF] using hx
      subst j
      rfl
    | inr q =>
      have hi : M i q = 1 := by simpa [setF] using hx
      have h : ∃ j, M j q = 1 := ⟨i, hi⟩
      simp only [partitionF, dif_pos h]
      rw [hd q _ i h.choose_spec hi]
