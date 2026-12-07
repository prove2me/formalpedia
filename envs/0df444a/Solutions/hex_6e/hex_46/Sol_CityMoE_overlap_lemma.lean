-- Prove2me | solution 1 for CityMoE.overlap_lemma
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:30:44.995961+00:00
-- url     : https://prove2.me/submissions/e80243f2-e902-4087-bb38-63e6e83657f9

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

namespace MoEAux

/-! ### Vectors -/

section Vec

variable {ι : Type*} [Fintype ι]

/-- real part of the inner product -/
def rip (x y : ι → ℂ) : ℝ := (star x ⬝ᵥ y).re

/-- Euclidean norm -/
noncomputable def nrm (x : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖

lemma rip_eq (x y : ι → ℂ) :
    rip x y = RCLike.re (inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma rip_self (x : ι → ℂ) : rip x x = nrm x ^ 2 := by
  rw [rip_eq, inner_self_eq_norm_sq]; rfl

lemma rip_le (x y : ι → ℂ) : rip x y ≤ nrm x * nrm y := by
  rw [rip_eq]; exact re_inner_le_norm _ _

lemma nrm_nonneg (x : ι → ℂ) : 0 ≤ nrm x := norm_nonneg _

lemma dot_adj (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

lemma psd_of_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  have hs : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    calc star (star x ⬝ᵥ (M *ᵥ x)) = star (M *ᵥ x) ⬝ᵥ x := by
          rw [Matrix.star_dotProduct, star_star]
      _ = star (Mᴴ *ᵥ x) ⬝ᵥ x := by rw [hM.eq]
      _ = _ := (dot_adj M x x).symm
  rw [Complex.nonneg_iff]
  refine ⟨h x, ?_⟩
  have := (Complex.conj_eq_iff_im).mp hs
  exact this.symm

lemma re_of_psd {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1

lemma rip_sum_left {I : Type*} (s : Finset I) (f : I → ι → ℂ) (y : ι → ℂ) :
    rip (∑ i ∈ s, f i) y = ∑ i ∈ s, rip (f i) y := by
  unfold rip
  rw [star_sum, sum_dotProduct, Complex.re_sum]

lemma rip_sum_right {I : Type*} (s : Finset I) (f : I → ι → ℂ) (y : ι → ℂ) :
    rip y (∑ i ∈ s, f i) = ∑ i ∈ s, rip y (f i) := by
  unfold rip
  rw [dotProduct_sum, Complex.re_sum]

end Vec

/-! ### Overlap lemma -/

theorem overlap_lemma' {ι I Kk : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype Kk]
    (P : I → Matrix ι ι ℂ) (hP : ∀ i, IsProjector (P i))
    (π : Kk → Equiv.Perm I) (hπ : ∀ i, Function.Bijective (fun k => π k i))
    (c : Kk → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hov : ∀ k i, (((c k ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (P i * P (π k i))ᴴ * (P i * P (π k i))).PosSemidef) :
    (((∑ k, c k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ i, P i).PosSemidef := by
  have hherm : ∀ i, (P i)ᴴ = P i := fun i => (hP i).1.eq
  refine psd_of_re ?_ fun x => ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, hherm]
  set u : I → ι → ℂ := fun i => P i *ᵥ x with hu
  -- pairwise bound
  have hpair : ∀ k i, rip (u i) (u (π k i)) ≤ c k * ((nrm (u i) ^ 2 + nrm (u (π k i)) ^ 2) / 2) := by
    intro k i
    set j := π k i
    have h1 : rip (u i) (u j) = rip (u i) ((P i * P j) *ᵥ u j) := by
      unfold rip
      congr 1
      symm
      calc star (u i) ⬝ᵥ (P i * P j) *ᵥ u j = star (u i) ⬝ᵥ P i *ᵥ (P j *ᵥ x) := by
            simp only [hu, Matrix.mulVec_mulVec, Matrix.mul_assoc, (hP j).2]
        _ = star (P i *ᵥ u i) ⬝ᵥ P j *ᵥ x := by rw [dot_adj, hherm]
        _ = _ := by simp only [hu, Matrix.mulVec_mulVec, (hP i).2]
    have h2 : nrm ((P i * P j) *ᵥ u j) ≤ c k * nrm (u j) := by
      have h := re_of_psd (hov k i) (u j)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, ← Matrix.mulVec_mulVec, dot_adj ((P i * P j)ᴴ),
        Matrix.conjTranspose_conjTranspose,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
      change 0 ≤ c k ^ 2 * rip (u j) (u j) - rip ((P i * P j) *ᵥ u j) ((P i * P j) *ᵥ u j) at h
      rw [rip_self, rip_self] at h
      refine (sq_le_sq₀ (nrm_nonneg _) (mul_nonneg (hc k) (nrm_nonneg _))).mp ?_
      nlinarith
    have h3 := rip_le (u i) ((P i * P j) *ᵥ u j)
    have h4 : nrm (u i) * nrm ((P i * P j) *ᵥ u j) ≤ nrm (u i) * (c k * nrm (u j)) :=
      mul_le_mul_of_nonneg_left h2 (nrm_nonneg _)
    nlinarith [sq_nonneg (nrm (u i) - nrm (u j)), hc k]
  set a : ℝ := ∑ i, nrm (u i) ^ 2 with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC0 : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc k
  have hS : (∑ i, P i) *ᵥ x = ∑ i, u i := by rw [Matrix.sum_mulVec]
  have h5 : rip x ((∑ i, P i) *ᵥ x) = a := by
    rw [hS, rip_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← rip_self]
    unfold rip
    congr 1
    calc star x ⬝ᵥ u i = star x ⬝ᵥ P i *ᵥ (P i *ᵥ x) := by
          simp only [hu, Matrix.mulVec_mulVec, (hP i).2]
      _ = _ := by rw [dot_adj, hherm]
  have h6 : nrm ((∑ i, P i) *ᵥ x) ^ 2 ≤ (∑ k, c k) * a := by
    rw [← rip_self, hS, rip_sum_left]
    calc ∑ i, rip (u i) (∑ j, u j) = ∑ i, ∑ k, rip (u i) (u (π k i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [rip_sum_right]
          exact ((Equiv.ofBijective _ (hπ i)).sum_comp (fun j => rip (u i) (u j))).symm
      _ = ∑ k, ∑ i, rip (u i) (u (π k i)) := Finset.sum_comm
      _ ≤ ∑ k, c k * a := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ∑ i, rip (u i) (u (π k i))
              ≤ ∑ i, c k * ((nrm (u i) ^ 2 + nrm (u (π k i)) ^ 2) / 2) :=
                Finset.sum_le_sum fun i _ => hpair k i
            _ = c k * a := by
                rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
                  Equiv.sum_comp (π k) (fun i => nrm (u i) ^ 2)]
                ring
      _ = (∑ k, c k) * a := by rw [Finset.sum_mul]
  have h7 := rip_le x ((∑ i, P i) *ᵥ x)
  rw [h5] at h7
  have h8 : a ≤ (∑ k, c k) * nrm x ^ 2 := by
    rcases ha0.lt_or_eq with hpos | h0
    · have : a * a ≤ ((∑ k, c k) * nrm x ^ 2) * a := by
        calc a * a ≤ (nrm x * nrm ((∑ i, P i) *ᵥ x)) * (nrm x * nrm ((∑ i, P i) *ᵥ x)) :=
              mul_self_le_mul_self ha0 h7
          _ = nrm x ^ 2 * nrm ((∑ i, P i) *ᵥ x) ^ 2 := by ring
          _ ≤ nrm x ^ 2 * ((∑ k, c k) * a) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hpos
    · rw [← h0]; exact mul_nonneg hC0 (sq_nonneg _)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  change 0 ≤ (∑ k, c k) * rip x x - rip x ((∑ i, P i) *ᵥ x)
  rw [h5, rip_self]
  linarith

end MoEAux

end CityMoE

open scoped BigOperators Matrix ComplexOrder

open CityMoE in
theorem solution {ι I Kk : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype Kk]
    (P : I → Matrix ι ι ℂ) (hP : ∀ i, IsProjector (P i))
    (π : Kk → Equiv.Perm I) (hπ : ∀ i, Function.Bijective (fun k => π k i))
    (c : Kk → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hov : ∀ k i, (((c k ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (P i * P (π k i))ᴴ * (P i * P (π k i))).PosSemidef) :
    (((∑ k, c k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ i, P i).PosSemidef :=
  CityMoE.MoEAux.overlap_lemma' P hP π hπ c hc hov
