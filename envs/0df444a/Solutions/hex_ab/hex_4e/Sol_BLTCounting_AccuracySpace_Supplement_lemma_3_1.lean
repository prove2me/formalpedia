-- Prove2me | solution 1 for BLTCounting.AccuracySpace.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:18:25.572671+00:00
-- url     : https://prove2.me/submissions/45a860bc-4fd6-4258-8213-b12c9f9c63f3

import Mathlib
import Definitions.hex_47.hex_5c.Def_BLTCounting_AccuracySpace_Supplement_Lattice

open BLTCounting.AccuracySpace
open BLTCounting.AccuracySpace.Supplement

namespace P2M_ab4eed0a

open Module

section Weyl

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- If `S` has rank at most `d` and `‖T x - S x‖ ≤ C ‖x‖` for all `x`, then the `d`-th
(zero-indexed) singular value of `T` is at most `C`. -/
lemma singularValues_le_of_rank_le (T S : E →ₗ[ℂ] F) (d : ℕ)
    (hS : finrank ℂ (LinearMap.range S) ≤ d)
    (C : ℝ) (hC : 0 ≤ C) (hTS : ∀ x, ‖T x - S x‖ ≤ C * ‖x‖) :
    T.singularValues d ≤ C := by
  by_cases hdN : finrank ℂ E ≤ d
  · rw [T.singularValues_of_finrank_le hdN]; exact hC
  push_neg at hdN
  let lam : Fin (finrank ℂ E) → ℝ := T.isSymmetric_adjoint_comp_self.eigenvalues rfl
  have hsq : T.singularValues d ^ 2 = lam ⟨d, hdN⟩ := T.sq_singularValues_of_lt rfl hdN
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank ℂ E = finrank ℂ E)
  let ι : Fin (d + 1) → Fin (finrank ℂ E) := fun j => ⟨j, by omega⟩
  have hι : Function.Injective ι := by
    intro i j h
    exact Fin.ext (by simpa [ι] using congrArg Fin.val h)
  let v : Fin (d + 1) → E := fun j => b (ι j)
  have hv : Orthonormal ℂ v := b.orthonormal.comp ι hι
  let g : (Fin (d + 1) → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ v
  have hnotinj : ¬ Function.Injective (S ∘ₗ g) := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_fin_fun] at h1
    have h2 : finrank ℂ (LinearMap.range (S ∘ₗ g)) ≤ finrank ℂ (LinearMap.range S) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range g S)
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push_neg at hnotinj
  obtain ⟨a, ha0, hane⟩ := hnotinj
  obtain ⟨x, hx⟩ : ∃ x : E, x = ∑ j, a j • v j := ⟨_, rfl⟩
  have hSx : S x = 0 := by
    rw [hx]
    have : g a = ∑ j, a j • v j := Fintype.linearCombination_apply ℂ v a
    rw [← this]
    exact ha0
  have hxx : inner ℂ x x = ∑ j, (starRingEnd ℂ) (a j) * a j := by
    rw [hx]; exact hv.inner_sum a a Finset.univ
  have hTTx : (LinearMap.adjoint T ∘ₗ T) x
      = ∑ j, (a j * (RCLike.ofReal (lam (ι j)) : ℂ)) • v j := by
    rw [hx, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]
    have := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis
      (rfl : finrank ℂ E = finrank ℂ E) (ι j)
    simp only [v, b, lam]
    rw [this, smul_smul]
    try rfl
  have hTxTx : inner ℂ (T x) (T x)
      = ∑ j, (starRingEnd ℂ) (a j) * (a j * (RCLike.ofReal (lam (ι j)) : ℂ)) := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply (LinearMap.adjoint T) T, hTTx]
    rw [hx]
    exact hv.inner_sum _ _ Finset.univ
  have hnx : ‖x‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
    have h := hxx
    rw [inner_self_eq_norm_sq_to_K] at h
    simp_rw [RCLike.conj_mul] at h
    exact_mod_cast h
  have hnTx : ‖T x‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 * lam (ι j) := by
    have h := hTxTx
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ∀ j, (starRingEnd ℂ) (a j) * (a j * (RCLike.ofReal (lam (ι j)) : ℂ))
        = (RCLike.ofReal ‖a j‖ : ℂ) ^ 2 * (RCLike.ofReal (lam (ι j)) : ℂ) := by
      intro j
      rw [← mul_assoc, RCLike.conj_mul]
    simp_rw [h2] at h
    exact_mod_cast h
  have hlam : ∀ j, lam ⟨d, hdN⟩ ≤ lam (ι j) := by
    intro j
    apply T.isSymmetric_adjoint_comp_self.eigenvalues_antitone rfl
    exact Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 j.isLt)
  have hx_pos : 0 < ‖x‖ ^ 2 := by
    rw [hnx]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hane
    have hj' : a j ≠ 0 := by simpa using hj
    have hpos : 0 < ‖a j‖ ^ 2 := pow_pos (norm_pos_iff.2 hj') 2
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j))
  have h1 : T.singularValues d ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [hsq, hnx, hnTx, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := hlam j
    have : 0 ≤ ‖a j‖ ^ 2 := by positivity
    nlinarith
  have h2 : ‖T x‖ ≤ C * ‖x‖ := by
    have := hTS x
    rwa [hSx, sub_zero] at this
  have h3 : ‖T x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : T.singularValues d ^ 2 ≤ C ^ 2 := by
    have := h1.trans h3
    exact le_of_mul_le_mul_right this hx_pos
  exact (pow_le_pow_iff_left₀ (T.singularValues_nonneg d) hC two_ne_zero).1 h4

end Weyl

lemma norm_toEuclideanLin_sq_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (∑ i, ∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h1 : ‖(Matrix.toEuclideanLin M x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
    rw [Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖x j‖)
  calc ‖(Matrix.toEuclideanLin M x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma hankel_frob_le (n : ℕ) (e : ℕ → ℂ) :
    ∑ r : Fin ((n + 1) / 2), ∑ s : Fin ((n + 1) / 2), ‖e ((r : ℕ) + (s : ℕ))‖ ^ 2
      ≤ (((n + 1) / 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range n, ‖e k‖ ^ 2 := by
  have h : ∀ r : Fin ((n + 1) / 2),
      ∑ s : Fin ((n + 1) / 2), ‖e ((r : ℕ) + (s : ℕ))‖ ^ 2 ≤ ∑ k ∈ Finset.range n, ‖e k‖ ^ 2 := by
    intro r
    rw [Fin.sum_univ_eq_sum_range (fun s => ‖e ((r : ℕ) + s)‖ ^ 2) ((n + 1) / 2)]
    rw [← Finset.sum_image (f := fun k => ‖e k‖ ^ 2) (g := fun s => (r : ℕ) + s)
      (fun a _ b _ hab => by simpa using hab)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
      obtain ⟨s, hs, rfl⟩ := hk
      have := r.isLt
      omega
    · intros; positivity
  calc _ ≤ ∑ r : Fin ((n + 1) / 2), ∑ k ∈ Finset.range n, ‖e k‖ ^ 2 :=
        Finset.sum_le_sum (fun r _ => h r)
    _ = _ := by simp

end P2M_ab4eed0a

theorem solution (n d : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (c : ℕ → ℂ) (η : ℝ)
    (herr : coeffErr n c sqrtSeq ≤ η)
    (hrank : (hankel ((n + 1) / 2) c).rank ≤ d) :
    singularCountAbove (hankel ((n + 1) / 2) sqrtSeq)
      (η * Real.sqrt (((n + 1) / 2 : ℕ) : ℝ)) ≤ d := by
  have hη : 0 ≤ η := le_trans (Real.sqrt_nonneg _) herr
  have hkey : singularValue (hankel ((n + 1) / 2) sqrtSeq) d
      ≤ η * Real.sqrt (((n + 1) / 2 : ℕ) : ℝ) := by
    unfold singularValue
    apply P2M_ab4eed0a.singularValues_le_of_rank_le _
      (Matrix.toEuclideanLin (hankel ((n + 1) / 2) c)) d
    · rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis] at hrank
      exact hrank
    · positivity
    · intro x
      rw [← LinearMap.sub_apply, ← map_sub]
      have h1 := P2M_ab4eed0a.norm_toEuclideanLin_sq_le
        (hankel ((n + 1) / 2) sqrtSeq - hankel ((n + 1) / 2) c) x
      have h2 : ∑ i, ∑ j, ‖(hankel ((n + 1) / 2) sqrtSeq - hankel ((n + 1) / 2) c) i j‖ ^ 2
          ≤ (((n + 1) / 2 : ℕ) : ℝ) * η ^ 2 := by
        have h3 := P2M_ab4eed0a.hankel_frob_le n (fun k => c k - sqrtSeq k)
        have h4 : ∑ k ∈ Finset.range n, ‖c k - sqrtSeq k‖ ^ 2 ≤ η ^ 2 := by
          have h5 : coeffErr n c sqrtSeq ^ 2 = ∑ k ∈ Finset.range n, ‖c k - sqrtSeq k‖ ^ 2 := by
            unfold coeffErr
            exact Real.sq_sqrt (Finset.sum_nonneg (fun k _ => by positivity))
          rw [← h5]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) herr 2
        calc _ = ∑ r : Fin ((n + 1) / 2), ∑ s : Fin ((n + 1) / 2),
              ‖c ((r : ℕ) + (s : ℕ)) - sqrtSeq ((r : ℕ) + (s : ℕ))‖ ^ 2 := by
              refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
              simp only [hankel, Matrix.sub_apply, Matrix.of_apply]
              rw [norm_sub_rev]
          _ ≤ _ := h3
          _ ≤ _ := by gcongr
      have h6 : ‖(Matrix.toEuclideanLin
            (hankel ((n + 1) / 2) sqrtSeq - hankel ((n + 1) / 2) c)) x‖ ^ 2
          ≤ (η * Real.sqrt (((n + 1) / 2 : ℕ) : ℝ) * ‖x‖) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ (((n + 1) / 2 : ℕ) : ℝ) * η ^ 2 * ‖x‖ ^ 2 := by gcongr
          _ = _ := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6
  unfold singularCountAbove
  refine le_trans (Finset.card_le_card (t := Finset.range d) ?_) (Finset.card_range d).le
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  by_contra hjd
  push_neg at hjd
  have hanti := (Matrix.toEuclideanLin (hankel ((n + 1) / 2) sqrtSeq)).singularValues_antitone hjd
  unfold singularValue at hkey hj
  linarith [hj.2]
