-- Prove2me | solution 1 for LefebvreVariations.linear_hash_single_bin_count
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:03:56.519698+00:00
-- url     : https://prove2.me/submissions/ad94d9a3-de66-4d99-af95-44378efcbc53

import Mathlib


/-- Random linear hashing over a prime field, the one-key case: a uniformly random linear map
`F_p^u → F_p^ℓ`, given by an `ℓ × u` matrix `Z`, sends any fixed nonzero key `R` to every bin `y`
with the same probability. Equivalently, exactly `p^{ℓ(u−1)}` of the `p^{ℓu}` matrices `Z` satisfy
`Z R = y`, so `Pr[h(R) = y] = p^{−ℓ}`. This is the uniform-bin fact behind the single-bin tail
bounds for random linear hashing (the case `k = 1` of the product-moment argument).
Source: elementary linear algebra (each of the `ℓ` rows is one affine condition on `u` coordinates
with a nonzero coefficient vector). -/
theorem solution (p : ℕ) [Fact p.Prime] (ℓ u : ℕ) (R : Fin u → ZMod p)
    (hR : R ≠ 0) (y : Fin ℓ → ZMod p) :
    Nat.card {Z : Matrix (Fin ℓ) (Fin u) (ZMod p) // Z.mulVec R = y} = p ^ (ℓ * (u - 1)) := by
  classical
  by_cases hu : u = 0
  · subst hu
    exfalso
    apply hR
    funext i
    exact Fin.elim0 i
  obtain ⟨i0, hi0⟩ : ∃ i, R i ≠ 0 := by
    by_contra h
    apply hR
    push Not at h
    funext i
    simpa using h i
  have rowEquiv : ∀ t : ZMod p, {v : Fin u → ZMod p // dotProduct v R = t} ≃
      ({i : Fin u // i ≠ i0} → ZMod p) := by
    intro t
    refine ⟨fun v k => v.1 k.1, fun w => ⟨fun j =>
      if h : j = i0 then (t - ∑ k, (if h' : k ≠ i0 then w ⟨k, h'⟩ else 0) * R k) * (R i0)⁻¹
      else w ⟨j, h⟩, ?_⟩, ?_, ?_⟩
    · show (∑ j, (if h : j = i0 then (t - ∑ k, (if h' : k ≠ i0 then w ⟨k, h'⟩ else (0 : ZMod p)) * R k) * (R i0)⁻¹ else w ⟨j, h⟩) * R j) = t
      have h0 : (if h : i0 = i0 then (t - ∑ k, (if h' : k ≠ i0 then w ⟨k, h'⟩ else (0 : ZMod p)) * R k) * (R i0)⁻¹ else w ⟨i0, h⟩) * R i0
          = (t - ∑ k, (if h' : k ≠ i0 then w ⟨k, h'⟩ else (0 : ZMod p)) * R k) := by
        rw [dif_pos rfl, mul_assoc, inv_mul_cancel₀ hi0, mul_one]
      have herase : (∑ j ∈ Finset.univ.erase i0,
            (if h : j = i0 then (t - ∑ k, (if h' : k ≠ i0 then w ⟨k, h'⟩ else (0 : ZMod p)) * R k) * (R i0)⁻¹ else w ⟨j, h⟩) * R j)
          = ∑ k, (if h' : k ≠ i0 then w ⟨k, h'⟩ else (0 : ZMod p)) * R k := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k => (if h' : k ≠ i0 then w ⟨k, h'⟩ else (0 : ZMod p)) * R k) (Finset.mem_univ i0)
        rw [dif_neg (not_ne_iff.mpr rfl), zero_mul, zero_add] at hsplit
        rw [← hsplit]
        apply Finset.sum_congr rfl
        intro j hj
        have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        rw [dif_neg hjne, dif_pos hjne]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), h0, herase, sub_add_cancel]
    · intro ⟨v, hv⟩
      apply Subtype.ext
      funext j
      by_cases hj : j = i0
      · rw [hj]
        show (if h : i0 = i0 then (t - ∑ k, (if h' : k ≠ i0 then v k else (0 : ZMod p)) * R k) * (R i0)⁻¹ else v i0) = v i0
        rw [dif_pos rfl]
        have hsplitv := Finset.add_sum_erase Finset.univ (fun k => v k * R k) (Finset.mem_univ i0)
        have hv' : (∑ k, v k * R k) = t := hv
        rw [hv'] at hsplitv
        have hS : (∑ k, (if h' : k ≠ i0 then v k else (0 : ZMod p)) * R k)
            = ∑ j ∈ Finset.univ.erase i0, v j * R j := by
          have hs := Finset.add_sum_erase Finset.univ
            (fun k => (if h' : k ≠ i0 then v k else (0 : ZMod p)) * R k) (Finset.mem_univ i0)
          rw [dif_neg (not_ne_iff.mpr rfl), zero_mul, zero_add] at hs
          rw [← hs]
          apply Finset.sum_congr rfl
          intro j hj
          rw [dif_pos (Finset.mem_erase.mp hj).1]
        rw [hS, ← hsplitv]
        rw [add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hi0, mul_one]
      · show (if h : j = i0 then (t - ∑ k, (if h' : k ≠ i0 then v k else (0 : ZMod p)) * R k) * (R i0)⁻¹ else v j) = v j
        rw [dif_neg hj]
    · intro w
      funext k
      show (if h : k.1 = i0 then (t - ∑ j, (if h' : j ≠ i0 then w ⟨j, h'⟩ else (0 : ZMod p)) * R j) * (R i0)⁻¹ else w ⟨k.1, h⟩) = w k
      rw [dif_neg k.2]
  have matEquiv : {Z : Matrix (Fin ℓ) (Fin u) (ZMod p) // Z.mulVec R = y} ≃
      (∀ _a : Fin ℓ, {i : Fin u // i ≠ i0} → ZMod p) := by
    refine ⟨fun Z a => (rowEquiv (y a)) ⟨Z.1 a, by
      have h := congrFun Z.2 a
      rwa [Matrix.mulVec_apply] at h⟩, fun W => ⟨fun a => ((rowEquiv (y a)).symm (W a)).1, by
      funext a
      exact ((rowEquiv (y a)).symm (W a)).2⟩, ?_, ?_⟩
    · intro ⟨Z, hZ⟩
      apply Subtype.ext
      funext a
      show ((rowEquiv (y a)).symm ((rowEquiv (y a)) ⟨Z a, _⟩)).1 = Z a
      exact congrArg Subtype.val ((rowEquiv (y a)).left_inv _)
    · intro W
      funext a
      show (rowEquiv (y a)) ((rowEquiv (y a)).symm (W a)) = W a
      exact (rowEquiv (y a)).right_inv (W a)
  calc Nat.card {Z : Matrix (Fin ℓ) (Fin u) (ZMod p) // Z.mulVec R = y}
      = Nat.card (∀ _a : Fin ℓ, {i : Fin u // i ≠ i0} → ZMod p) := Nat.card_congr matEquiv
    _ = ∏ _a : Fin ℓ, Nat.card ({i : Fin u // i ≠ i0} → ZMod p) := Nat.card_pi
    _ = ∏ _a : Fin ℓ, p ^ (u - 1) := by
        congr with a
        rw [Nat.card_pi]
        simp
    _ = p ^ (ℓ * (u - 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

