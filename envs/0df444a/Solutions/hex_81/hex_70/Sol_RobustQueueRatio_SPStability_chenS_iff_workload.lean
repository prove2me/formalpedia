-- Prove2me | solution 1 for RobustQueueRatio.SPStability.chenS_iff_workload
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:52.177945+00:00
-- url     : https://prove2.me/submissions/b8b1571f-cd1d-4305-a6d3-f8cc3ecc4307

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_e1.hex_9a.Def_RobustQueueRatio_SPStability_WorkloadChenCert

open Matrix RobustQueueRatio.SPStability

namespace ChenIff

lemma sum_ext {J : ℕ} (b : Finset (Fin J)) (f : Fin J → ℝ) (hf : ∀ j, j ∉ b → f j = 0) :
    ∑ j : b, f j.val = ∑ j, f j := by
  rw [Finset.sum_coe_sort b f]
  exact Finset.sum_subset (Finset.subset_univ b) (fun j _ hj => hf j hj)

/-- the submatrix product with columns in `c` equals the full product with the zero extension -/
lemma sub_mulVec {J : ℕ} (R : Matrix (Fin J) (Fin J) ℝ) (a c : Finset (Fin J))
    (x : Fin J → ℝ) (hx : ∀ j, j ∉ c → x j = 0) (i : a) :
    (R.submatrix (Subtype.val : a → Fin J) (Subtype.val : c → Fin J) *ᵥ (fun j => x j.val)) i
      = (R *ᵥ x) i.val := by
  simp only [mulVec, dotProduct, submatrix_apply]
  exact sum_ext c (fun j => R i.val j * x j) (fun j hj => by simp [hx j hj])

end ChenIff

open ChenIff in
theorem solution {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (p : Fin J → ℝ)
    (hB : IsUnit B.det) :
    IsChenS B⁻¹ (B⁻¹ *ᵥ p) ↔
      IsCompletelyS B⁻¹ ∧ ∃ h : Fin J → ℝ, (∀ j, 0 < h j) ∧ IsWorkloadChenCert B p h := by
  have hRB : B⁻¹ * B = 1 := nonsing_inv_mul B hB
  have hBR : B * B⁻¹ = 1 := mul_nonsing_inv B hB
  constructor
  · rintro ⟨hcs, h, hpos, hcert⟩
    refine ⟨hcs, h, hpos, ?_⟩
    intro a ha y hy0 hya hyc
    set x : Fin J → ℝ := B *ᵥ y - p with hx
    have hxa : ∀ j, j ∉ (aᶜ : Finset (Fin J)) → x j = 0 := by
      intro j hj
      have hja : j ∈ a := by simpa using hj
      simp [hx, hya j hja]
    have hy : y = B⁻¹ *ᵥ p + B⁻¹ *ᵥ x := by
      rw [hx, mulVec_sub, mulVec_mulVec, hRB, one_mulVec]; abel
    have key := hcert a ha (fun j => x j.val) (fun j => by
        have hj : j.val ∉ a := Finset.mem_compl.mp j.2
        have := hyc j.val hj
        simp only [hx, Pi.sub_apply]; linarith)
      (fun i => by
        rw [sub_mulVec B⁻¹ _ _ x hxa i]
        have hi : i.val ∉ a := Finset.mem_compl.mp i.2
        have := congrFun hy i.val
        simp only [Pi.add_apply] at this
        rw [← this]; exact hy0 _ hi)
    have hterm : ∀ i : a, h i * ((B⁻¹ *ᵥ p) i + (B⁻¹.submatrix (Subtype.val : a → Fin J)
        (Subtype.val : (aᶜ : Finset (Fin J)) → Fin J) *ᵥ (fun j => x j.val)) i) = h i * y i := by
      intro i
      rw [sub_mulVec B⁻¹ _ _ x hxa i]
      have := congrFun hy i.val
      simp only [Pi.add_apply] at this
      rw [this]
    simp only [hterm] at key
    rw [sum_ext a (fun i => h i * y i) (fun j hj => by simp [hy0 j hj])] at key
    exact key
  · rintro ⟨hcs, h, hpos, hcert⟩
    refine ⟨hcs, h, hpos, ?_⟩
    intro a ha u hu hueq
    set x : Fin J → ℝ := fun i => if hi : i ∈ (aᶜ : Finset (Fin J)) then u ⟨i, hi⟩ else 0 with hx
    have hxa : ∀ j, j ∉ (aᶜ : Finset (Fin J)) → x j = 0 := by
      intro j hj; simp only [hx, dif_neg hj]
    have hxu : (fun j : (aᶜ : Finset (Fin J)) => x j.val) = u := by
      funext j; simp only [hx, dif_pos j.2]
    set y : Fin J → ℝ := B⁻¹ *ᵥ p + B⁻¹ *ᵥ x with hy
    have hBy : B *ᵥ y = p + x := by
      rw [hy, mulVec_add, mulVec_mulVec, mulVec_mulVec, hBR, one_mulVec, one_mulVec]
    have hy0 : ∀ i, i ∉ a → y i = 0 := by
      intro i hi
      have hic : i ∈ (aᶜ : Finset (Fin J)) := by simpa using hi
      have := hueq ⟨i, hic⟩
      rw [← hxu, sub_mulVec B⁻¹ _ _ x hxa ⟨i, hic⟩] at this
      simpa [hy] using this
    have key := hcert a ha y hy0
      (fun i hi => by
        rw [hBy, Pi.add_apply, hxa i (by simpa using hi), add_zero])
      (fun i hi => by
        have hic : i ∈ (aᶜ : Finset (Fin J)) := by simpa using hi
        rw [hBy, Pi.add_apply]
        have : x i = u ⟨i, hic⟩ := by simp only [hx, dif_pos hic]
        rw [this]; linarith [hu ⟨i, hic⟩])
    rw [← sum_ext a (fun i => h i * y i) (fun j hj => by simp [hy0 j hj])] at key
    rw [← hxu]
    convert key using 2 with i
    rw [sub_mulVec B⁻¹ _ _ x hxa i, hy, Pi.add_apply]
