-- Prove2me | solution 1 for HaahQSP.Decomp.induction_step_unique
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T01:48:14.837874+00:00
-- url     : https://prove2.me/submissions/ca0e9538-4f24-4616-ab05-cf89e930be88

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_28.Def_HaahQSP_Decomp_Setting

open HaahQSP.Decomp
open scoped Matrix

namespace HaahQSPPortInd

private lemma unitCircle_infinite : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  let f : ℝ → ℂ := fun r => ⟨(1 - r ^ 2) / (1 + r ^ 2), (2 * r) / (1 + r ^ 2)⟩
  have hden : ∀ r : ℝ, (0 : ℝ) < 1 + r ^ 2 := fun r => by positivity
  have hmem : Set.range f ⊆ {z : ℂ | ‖z‖ = 1} := by
    rintro _ ⟨r, rfl⟩
    change ‖f r‖ = 1
    have hd : (1 + r ^ 2 : ℝ) ≠ 0 := ne_of_gt (hden r)
    have hsq' : (f r).re ^ 2 + (f r).im ^ 2 = 1 := by
      change ((1 - r ^ 2) / (1 + r ^ 2)) ^ 2 + ((2 * r) / (1 + r ^ 2)) ^ 2 = 1
      field_simp [hd]
      ring
    rw [Complex.norm_eq_sqrt_sq_add_sq, hsq', Real.sqrt_one]
  have hinj : Function.Injective f := by
    intro a b hab
    have hre : (1 - a ^ 2) / (1 + a ^ 2) = (1 - b ^ 2) / (1 + b ^ 2) := congr_arg Complex.re hab
    have him : (2 * a) / (1 + a ^ 2) = (2 * b) / (1 + b ^ 2) := congr_arg Complex.im hab
    have ha : (1 + a ^ 2 : ℝ) ≠ 0 := ne_of_gt (hden a)
    have hb : (1 + b ^ 2 : ℝ) ≠ 0 := ne_of_gt (hden b)
    have h1 : 1 + (1 - a ^ 2) / (1 + a ^ 2) = 2 / (1 + a ^ 2) := by
      field_simp [ha]; ring
    have h2 : 1 + (1 - b ^ 2) / (1 + b ^ 2) = 2 / (1 + b ^ 2) := by
      field_simp [hb]; ring
    have hinv : (1 + a ^ 2 : ℝ) = 1 + b ^ 2 := by
      have h3 : (2 : ℝ) / (1 + a ^ 2) = 2 / (1 + b ^ 2) := by linarith
      field_simp [ha, hb] at h3
      linarith
    rw [hinv] at him
    field_simp [hb] at him
    linarith
  exact (Set.infinite_range_of_injective hinj).mono hmem

private lemma coeff_eq_zero_of_sum_Icc_eq_zero_on_circle (M : ℕ) (f : ℤ → ℂ)
    (hf : ∀ η : ℂ, ‖η‖ = 1 → ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), η ^ j * f j = 0) :
    ∀ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f j = 0 := by
  let p : Polynomial ℂ :=
    ∑ k ∈ Finset.range (2 * M + 1), Polynomial.C (f ((k : ℤ) - (M : ℤ))) * Polynomial.X ^ k
  have hp_eval : ∀ η : ℂ, ‖η‖ = 1 → p.eval η = 0 := by
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hsum : p.eval η = η ^ (M : ℤ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), η ^ j * f j := by
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => (k : ℤ) - (M : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨(j + (M : ℤ)).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]; omega
        · omega
      · intro k _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hpow : η ^ k = η ^ (M : ℤ) * η ^ ((k : ℤ) - (M : ℤ)) := by
          rw [← zpow_add₀ hη0, add_sub_cancel, zpow_natCast]
        rw [hpow]
        ring
    rw [hsum, hf η hη, mul_zero]
  have hp0 : p = 0 := by
    by_contra hne
    have hfin : {z : ℂ | p.eval z = 0}.Finite := by
      refine (p.roots.toFinset.finite_toSet).subset fun z hz => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def]
      exact hz
    exact unitCircle_infinite (hfin.subset fun z hz => hp_eval z hz)
  intro j hj
  rw [Finset.mem_Icc] at hj
  let k : ℕ := (j + (M : ℤ)).toNat
  have hk_lt : k < 2 * M + 1 := by omega
  have hkj : (k : ℤ) - (M : ℤ) = j := by omega
  have hcoeff : p.coeff k = f ((k : ℤ) - (M : ℤ)) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk_lt) hnot
  have h0 : p.coeff k = 0 := by rw [hp0, Polynomial.coeff_zero]
  rw [hkj] at hcoeff
  rw [← hcoeff, h0]

private lemma mat_coeff_eq_zero_of_sum_Icc_eq_zero_on_circle (M : ℕ) (D : ℤ → Mat2)
    (hD : ∀ η : ℂ, ‖η‖ = 1 → ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), η ^ j • D j = 0) :
    ∀ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), D j = 0 := by
  intro j hj
  ext r c
  refine coeff_eq_zero_of_sum_Icc_eq_zero_on_circle M (fun k => D k r c) ?_ j hj
  intro η hη
  have h0 := congr_arg (fun A : Mat2 => A r c) (hD η hη)
  simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h0

private lemma sum_Icc_mul_sum_Icc (n : ℕ) (a b : ℤ → ℂ) (t : ℂ) (ht : t ≠ 0) :
    (∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ i * a i) *
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ j * b j) =
    ∑ k ∈ Finset.Icc (-(2 * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ),
      t ^ k * ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then a i * b (k - i) else 0 := by
  calc
    (∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ i * a i) *
        (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ j * b j)
      = ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          t ^ i * a i * (t ^ j * b j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ∑ k ∈ Finset.Icc (-(2 * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ),
            if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
              t ^ k * (a i * b (k - i))
            else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Icc] at hj
            rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
            refine ⟨by omega, by omega⟩
          · intro j₁ _ j₂ _ h; omega
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hk
            exact ⟨k - i, Finset.mem_Icc.mpr hk.2, by omega⟩
          · intro j _
            have hpow : t ^ (i + j) = t ^ i * t ^ j := zpow_add₀ ht i j
            have hsub : i + j - i = j := by omega
            rw [hpow, hsub]
            ring
    _ = ∑ k ∈ Finset.Icc (-(2 * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ),
          ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
              t ^ k * (a i * b (k - i))
            else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc (-(2 * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ),
          t ^ k * ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then a i * b (k - i) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp

private lemma det_leading_eq_zero (n : ℕ) (hn : 0 < n) (C : ℤ → Mat2) (hC : PSet n C) :
    (C (n : ℤ)).det = 0 ∧ (C (-(n : ℤ))).det = 0 := by
  let f : ℤ → ℂ := fun k =>
    (∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
        C i 0 0 * C (k - i) 1 1 - C i 0 1 * C (k - i) 1 0
      else 0) - (if k = 0 then 1 else 0)
  have hf : ∀ η : ℂ, ‖η‖ = 1 →
      ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ), η ^ k * f k = 0 := by
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hdet1 : (eval n C η).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (hC.2 η hη)).2
    have hev : ∀ r c : Fin 2, eval n C η r c =
        ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), η ^ i * C i r c := by
      intro r c
      simp [eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := sum_Icc_mul_sum_Icc n (fun i => C i 0 0) (fun j => C j 1 1) η hη0
    have h2 := sum_Icc_mul_sum_Icc n (fun i => C i 0 1) (fun j => C j 1 0) η hη0
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hconst : ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
        η ^ k * (if k = 0 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd h0mem hnot
    have hmain : ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ), η ^ k * f k =
        (eval n C η).det - 1 := by
      simp only [f, mul_sub, Finset.sum_sub_distrib, hconst]
      congr 1
      rw [Matrix.det_fin_two, hev 0 0, hev 1 1, hev 0 1, hev 1 0, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hmain, hdet1, sub_self]
  constructor
  · have h2n_mem : ((2 * n : ℕ) : ℤ) ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hzero := coeff_eq_zero_of_sum_Icc_eq_zero_on_circle (2 * n) f hf ((2 * n : ℕ) : ℤ) h2n_mem
    have h2n_ne : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
    simp only [f, h2n_ne, ↓reduceIte, sub_zero] at hzero
    rw [Finset.sum_eq_single (n : ℤ)] at hzero
    · have hsub : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by omega
      have hn_mem : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rw [Finset.mem_Icc]; omega
      rw [hsub, if_pos hn_mem] at hzero
      rw [Matrix.det_fin_two]
      exact hzero
    · intro i hi hine
      rw [Finset.mem_Icc] at hi
      have hnot : ((2 * n : ℕ) : ℤ) - i ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [if_neg hnot]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr (by omega)) hnot
  · have hm2n_mem : (-((2 * n : ℕ) : ℤ)) ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hzero := coeff_eq_zero_of_sum_Icc_eq_zero_on_circle (2 * n) f hf (-((2 * n : ℕ) : ℤ)) hm2n_mem
    have hm2n_ne : (-((2 * n : ℕ) : ℤ)) ≠ 0 := by omega
    simp only [f, hm2n_ne, ↓reduceIte, sub_zero] at hzero
    rw [Finset.sum_eq_single (-(n : ℤ))] at hzero
    · have hsub : -((2 * n : ℕ) : ℤ) - -(n : ℤ) = -(n : ℤ) := by omega
      have hmn_mem : (-(n : ℤ)) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rw [Finset.mem_Icc]; omega
      rw [hsub, if_pos hmn_mem] at hzero
      rw [Matrix.det_fin_two]
      exact hzero
    · intro i hi hine
      rw [Finset.mem_Icc] at hi
      have hnot : -((2 * n : ℕ) : ℤ) - i ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [if_neg hnot]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr (by omega)) hnot

private lemma leading_orth (n : ℕ) (hn : 0 < n) (C : ℤ → Mat2) (hC : PSet n C) :
    C (n : ℤ) * (C (-(n : ℤ)))ᴴ = 0 := by
  ext r c
  let f : ℤ → ℂ := fun k =>
    (∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
        (C i * (C (-(k - i)))ᴴ) r c
      else 0) - (if k = 0 then (1 : Mat2) r c else 0)
  have hf : ∀ η : ℂ, ‖η‖ = 1 →
      ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ), η ^ k * f k = 0 := by
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hinv : star η = η⁻¹ := by
      have hmul : η * star η = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; simp
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    have hunit : eval n C η * (eval n C η)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp
        (Matrix.specialUnitaryGroup_le_unitaryGroup (hC.2 η hη))
    have hdag : (eval n C η)ᴴ =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), η ^ j • (C (-j))ᴴ := by
      rw [eval, Matrix.conjTranspose_sum]
      refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro j hj; exact ⟨-j, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩
      · intro j _
        rw [Matrix.conjTranspose_smul, neg_neg, star_zpow₀, hinv, inv_zpow, ← zpow_neg]
    have hev1 : ∀ l : Fin 2, eval n C η r l =
        ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), η ^ i * C i r l := by
      intro l
      simp [eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hev2 : ∀ l : Fin 2, (eval n C η)ᴴ l c =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), η ^ j * (C (-j))ᴴ l c := by
      intro l
      rw [hdag]
      simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hconst : ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
        η ^ k * (if k = 0 then (1 : Mat2) r c else 0) = (1 : Mat2) r c := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd h0mem hnot
    have hprod : (eval n C η * (eval n C η)ᴴ) r c =
        ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
          η ^ k * ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if k - i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
              (C i * (C (-(k - i)))ᴴ) r c
            else 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hev1 0, hev1 1, hev2 0, hev2 1,
        sum_Icc_mul_sum_Icc n (fun i => C i r 0) (fun j => (C (-j))ᴴ 0 c) η hη0,
        sum_Icc_mul_sum_Icc n (fun i => C i r 1) (fun j => (C (-j))ᴴ 1 c) η hη0,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
      · simp
    have hmain : ∑ k ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ), η ^ k * f k =
        (eval n C η * (eval n C η)ᴴ) r c - (1 : Mat2) r c := by
      simp only [f, mul_sub, Finset.sum_sub_distrib, hconst, hprod]
    rw [hmain, hunit, sub_self]
  have h2n_mem : ((2 * n : ℕ) : ℤ) ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have hzero := coeff_eq_zero_of_sum_Icc_eq_zero_on_circle (2 * n) f hf ((2 * n : ℕ) : ℤ) h2n_mem
  have h2n_ne : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  simp only [f, h2n_ne, ↓reduceIte, sub_zero] at hzero
  rw [Finset.sum_eq_single (n : ℤ)] at hzero
  · have hsub : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by omega
    have hn_mem : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rw [Finset.mem_Icc]; omega
    rw [hsub, if_pos hn_mem] at hzero
    simpa using hzero
  · intro i hi hine
    rw [Finset.mem_Icc] at hi
    have hnot : ((2 * n : ℕ) : ℤ) - i ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rw [Finset.mem_Icc]; omega
    rw [if_neg hnot]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr (by omega)) hnot

private lemma trace_conjTranspose_mul_self_eq_sum (M : Mat2) :
    (Mᴴ * M).trace = ((‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
  have hsq : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, hsq, hsq, hsq]
  push_cast
  ring

private lemma trace_conjTranspose_mul_self_ne_zero {M : Mat2} (hM : M ≠ 0) :
    (Mᴴ * M).trace ≠ 0 := by
  rw [trace_conjTranspose_mul_self_eq_sum]
  intro h0
  have hre : ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 = 0 := by
    exact_mod_cast h0
  have h00 : ‖M 0 0‖ = 0 := by nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖, norm_nonneg (M 0 0)]
  have h01 : ‖M 0 1‖ = 0 := by nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖, norm_nonneg (M 0 1)]
  have h10 : ‖M 1 0‖ = 0 := by nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖, norm_nonneg (M 1 0)]
  have h11 : ‖M 1 1‖ = 0 := by nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖, norm_nonneg (M 1 1)]
  apply hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [norm_eq_zero.mp h00, norm_eq_zero.mp h01,
    norm_eq_zero.mp h10, norm_eq_zero.mp h11]

private lemma eq_zero_of_conjTranspose_mul_self_eq_zero {M : Mat2} (h : Mᴴ * M = 0) : M = 0 := by
  by_contra hne
  have htr := trace_conjTranspose_mul_self_ne_zero hne
  rw [h, Matrix.trace_zero] at htr
  exact htr rfl

private lemma cayley_hamilton_two (M : Mat2) :
    M * M = M.trace • M - M.det • (1 : Mat2) := by
  ext i j
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma isRankOneProj_one_sub {P : Mat2} (hP : IsRankOneProj P) :
    IsRankOneProj (1 - P) := by
  rcases hP with ⟨hH, hPP, htr⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hPP]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num

private lemma det_eq_zero_of_isRankOneProj {P : Mat2} (hP : IsRankOneProj P) :
    P.det = 0 := by
  have hch := cayley_hamilton_two P
  rw [hP.2.1, hP.2.2, one_smul] at hch
  have h0 : P.det • (1 : Mat2) = 0 := by
    have h1 : P - (P - P.det • (1 : Mat2)) = 0 := by rw [← hch, sub_self]
    simpa using h1
  have h00 := congr_arg (fun M : Mat2 => M 0 0) h0
  simpa using h00

private lemma prim_mem_su2 {P : Mat2} (hP : IsRankOneProj P) {η : ℂ} (hη : ‖η‖ = 1) :
    prim P η ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hη0 : η ≠ 0 := by intro h; simp [h] at hη
  have hinv : star η = η⁻¹ := by
    have hmul : η * star η = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; simp
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · have hstar : star (prim P η) = η⁻¹ • P + η • (1 - P) := by
      change (η • P + η⁻¹ • (1 - P))ᴴ = _
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hP.1.eq, (isRankOneProj_one_sub hP).1.eq, hinv, star_inv₀, hinv, inv_inv]
    rw [hstar, prim]
    have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.2.1, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.2.1, sub_self]
    have hQQ : (1 - P) * (1 - P) = 1 - P := (isRankOneProj_one_sub hP).2.1
    calc
      (η • P + η⁻¹ • (1 - P)) * (η⁻¹ • P + η • (1 - P))
        = (η * η⁻¹) • (P * P) + (η * η) • (P * (1 - P)) +
            (η⁻¹ * η⁻¹) • ((1 - P) * P) + (η⁻¹ * η) • ((1 - P) * (1 - P)) := by
              simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                mul_comm η⁻¹ η]
              abel
      _ = 1 := by
            rw [hPQ, hQP, hP.2.1, hQQ, mul_inv_cancel₀ hη0, inv_mul_cancel₀ hη0]
            simp
  · have hdetP : P.det = 0 := det_eq_zero_of_isRankOneProj hP
    have htrP : P.trace = 1 := hP.2.2
    rw [Matrix.det_fin_two] at hdetP
    rw [Matrix.trace_fin_two] at htrP
    rw [prim, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hmul : η * η⁻¹ = 1 := mul_inv_cancel₀ hη0
    linear_combination (η - η⁻¹) ^ 2 * hdetP + (η - η⁻¹) * η⁻¹ * htrP + hmul

private noncomputable def projOfRankOne (M : Mat2) : Mat2 :=
  (Mᴴ * M).trace⁻¹ • (Mᴴ * M)

private lemma isRankOneProj_projOfRankOne {M : Mat2} (hM : M ≠ 0) (hdet : M.det = 0) :
    IsRankOneProj (projOfRankOne M) := by
  set A := Mᴴ * M
  have htr_ne : A.trace ≠ 0 := trace_conjTranspose_mul_self_ne_zero hM
  have htr_real : star A.trace = A.trace := by
    rw [trace_conjTranspose_mul_self_eq_sum M, Complex.star_def, Complex.conj_ofReal]
  have hdetA : A.det = 0 := by rw [Matrix.det_mul, hdet, mul_zero]
  have hCH : A * A = A.trace • A := by
    have := cayley_hamilton_two A
    rw [hdetA, zero_smul, sub_zero] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, projOfRankOne, Matrix.conjTranspose_smul, star_inv₀, htr_real,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [projOfRankOne, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCH, smul_smul]
    congr 1
    change A.trace⁻¹ * A.trace⁻¹ * A.trace = A.trace⁻¹
    field_simp [htr_ne]
  · rw [projOfRankOne, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

private lemma mul_one_sub_projOfRankOne {M : Mat2} (hM : M ≠ 0) (hdet : M.det = 0) :
    M * (1 - projOfRankOne M) = 0 := by
  set P := projOfRankOne M
  have hP := isRankOneProj_projOfRankOne hM hdet
  have htr_ne := trace_conjTranspose_mul_self_ne_zero hM
  have hMM : Mᴴ * M = (Mᴴ * M).trace • P := by
    dsimp only [P]
    rw [projOfRankOne, smul_smul, mul_inv_cancel₀ htr_ne, one_smul]
  apply eq_zero_of_conjTranspose_mul_self_eq_zero
  calc
    (M * (1 - P))ᴴ * (M * (1 - P))
      = (1 - P)ᴴ * (Mᴴ * M) * (1 - P) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (1 - P) * ((Mᴴ * M).trace • P) * (1 - P) := by
          rw [(isRankOneProj_one_sub hP).1.eq]
          conv_lhs => rw [hMM]
    _ = (Mᴴ * M).trace • (((1 - P) * P) * (1 - P)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = 0 := by
          have h0 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.2.1, sub_self]
          rw [h0, zero_mul, smul_zero]

private lemma eq_one_sub_of_mul_eq_zero {P K : Mat2}
    (hP : IsRankOneProj P) (hK : IsRankOneProj K) (hPK : P * K = 0) : K = 1 - P := by
  have hKP : K * P = 0 := by
    have h := congr_arg Matrix.conjTranspose hPK
    rw [Matrix.conjTranspose_mul, hK.1.eq, hP.1.eq, Matrix.conjTranspose_zero] at h
    exact h
  set R : Mat2 := 1 - (P + K)
  have hRH : Rᴴ = R := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_add,
      hP.1.eq, hK.1.eq]
  have hRR : R * R = R := by
    have hPQ : (P + K) * (P + K) = P + K := by
      rw [add_mul, mul_add, mul_add, hP.2.1, hK.2.1, hPK, hKP]
      simp
    simp only [R, sub_mul, mul_sub, one_mul, mul_one, hPQ]
    abel
  have hRtr : R.trace = 0 := by
    simp only [R, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_add, hP.2.2, hK.2.2]
    norm_num
  have hR0 : R = 0 := by
    by_contra hne
    have htr := trace_conjTranspose_mul_self_ne_zero hne
    rw [hRH, hRR, hRtr] at htr
    exact htr rfl
  have hsum : P + K = 1 := (sub_eq_zero.mp hR0).symm
  exact eq_sub_of_add_eq' hsum

private lemma eq_one_sub_projOfRankOne_of_mul_eq_zero {M K : Mat2}
    (hM : M ≠ 0) (hdet : M.det = 0) (hK : IsRankOneProj K) (hMK : M * K = 0) :
    K = 1 - projOfRankOne M := by
  have hP := isRankOneProj_projOfRankOne hM hdet
  have hPK : projOfRankOne M * K = 0 := by
    rw [projOfRankOne, Matrix.smul_mul, Matrix.mul_assoc, hMK, Matrix.mul_zero, smul_zero]
  exact eq_one_sub_of_mul_eq_zero hP hK hPK

private lemma eval_mul_prim_eq_sum (n : ℕ) (C : ℤ → Mat2) (hC : ∀ j : ℤ, (n : ℤ) < |j| → C j = 0)
    (K : Mat2) (t : ℂ) (ht : t ≠ 0) :
    eval n C t * prim K t =
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
        t ^ k • (C (k - 1) * K + C (k + 1) * (1 - K)) := by
  have hmul_sum : eval n C t * prim K t =
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ (j + 1) • (C j * K)) +
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ (j - 1) • (C j * (1 - K))) := by
    rw [eval, prim, mul_add, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, zpow_add₀ ht, zpow_one]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, zpow_sub₀ ht, zpow_one, div_eq_mul_inv]
  have hshift1 : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ (j + 1) • (C j * K) =
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), t ^ k • (C (k - 1) * K) := by
    have hsub : Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) + 1) ⊆
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; exact ⟨k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩
      · intro j _; simp
    · intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      have hgt : (n : ℤ) < |k - 1| := by
        rcases le_or_gt 0 (k - 1) with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      rw [hC (k - 1) hgt, zero_mul, smul_zero]
  have hshift2 : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), t ^ (j - 1) • (C j * (1 - K)) =
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), t ^ k • (C (k + 1) * (1 - K)) := by
    have hsub : Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) - 1) ⊆
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; exact ⟨k + 1, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩
      · intro j _; simp
    · intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      have hgt : (n : ℤ) < |k + 1| := by
        rcases le_or_gt 0 (k + 1) with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      rw [hC (k + 1) hgt, zero_mul, smul_zero]
  rw [hmul_sum, hshift1, hshift2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add]

private lemma reduce_of_ann (n : ℕ) (hn : 0 < n) (C : ℤ → Mat2) (hC : ESet n C)
    (K : Mat2) (hK : IsRankOneProj K)
    (hpos : C (n : ℤ) * K = 0) (hneg : C (-(n : ℤ)) * (1 - K) = 0) :
    ∃ C' : ℤ → Mat2, ESet (n - 1) C' ∧
      ∀ t : ℂ, t ≠ 0 → eval n C t * prim K t = eval (n - 1) C' t := by
  let C' : ℤ → Mat2 := fun j => C (j - 1) * K + C (j + 1) * (1 - K)
  have hC'_deg : ∀ j : ℤ, ((n - 1 : ℕ) : ℤ) < |j| → C' j = 0 := by
    intro j hj
    dsimp only [C']
    by_cases hj1 : ((n + 1 : ℕ) : ℤ) < |j|
    · have h1 : (n : ℤ) < |j - 1| := by
        have htri : |j| ≤ |j - 1| + 1 := by simpa using abs_add_le (j - 1) (1 : ℤ)
        omega
      have h2 : (n : ℤ) < |j + 1| := by
        have htri : |j| ≤ |j + 1| + 1 := by simpa using abs_add_le (j + 1) (-1 : ℤ)
        omega
      rw [hC.1.1 (j - 1) h1, hC.1.1 (j + 1) h2, zero_mul, zero_mul, add_zero]
    · by_cases hjp1 : j = (n : ℤ) + 1
      · subst hjp1
        have h1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
        have h2 : (n : ℤ) < |(n : ℤ) + 1 + 1| := by rw [abs_of_nonneg (by omega)]; omega
        rw [h1, hpos, hC.1.1 _ h2, zero_mul, add_zero]
      · by_cases hjm1 : j = -((n : ℤ) + 1)
        · subst hjm1
          have h1 : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by omega
          have h2 : (n : ℤ) < |-((n : ℤ) + 1) - 1| := by rw [abs_of_neg (by omega)]; omega
          rw [h1, hneg, hC.1.1 _ h2, zero_mul, zero_add]
        · have habs : |j| = (n : ℤ) := by
            rcases le_or_gt 0 j with h0 | h0
            · rw [abs_of_nonneg h0] at hj hj1 ⊢; omega
            · rw [abs_of_neg h0] at hj hj1 ⊢; omega
          rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
          · have h1 : (n : ℤ) - 1 = -(n : ℤ) + (2 * (n : ℤ) - 1) := by ring
            have hodd : Odd (2 * (n : ℤ) - 1) := ⟨(n : ℤ) - 1, by ring⟩
            have h2 : (n : ℤ) < |(n : ℤ) + 1| := by rw [abs_of_nonneg (by omega)]; omega
            rw [h1, hC.2 _ hodd, hC.1.1 _ h2, zero_mul, zero_mul, add_zero]
          · have h1 : (n : ℤ) < |-(n : ℤ) - 1| := by rw [abs_of_neg (by omega)]; omega
            have hodd : Odd (1 : ℤ) := ⟨0, by ring⟩
            rw [hC.1.1 _ h1, hC.2 1 hodd, zero_mul, zero_mul, add_zero]
  have heval_eq : ∀ t : ℂ, t ≠ 0 → eval n C t * prim K t = eval (n - 1) C' t := by
    intro t ht
    rw [eval_mul_prim_eq_sum n C hC.1.1 K t ht, eval]
    have hsub : Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) ⊆
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    exact (Finset.sum_subset hsub fun k _ hnot => by
      rw [Finset.mem_Icc] at hnot
      have hgt : ((n - 1 : ℕ) : ℤ) < |k| := by
        rcases le_or_gt 0 k with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      change t ^ k • C' k = 0
      rw [hC'_deg k hgt, smul_zero]).symm
  refine ⟨C', ⟨⟨hC'_deg, ?_⟩, ?_⟩, heval_eq⟩
  · intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    rw [← heval_eq η hη0]
    exact Submonoid.mul_mem _ (hC.1.2 η hη) (prim_mem_su2 hK hη)
  · intro k hk
    dsimp only [C']
    have h1 : -((n - 1 : ℕ) : ℤ) + k - 1 = -(n : ℤ) + k := by omega
    have h2 : -((n - 1 : ℕ) : ℤ) + k + 1 = -(n : ℤ) + (k + 2) := by omega
    have hk2 : Odd (k + 2) := by
      obtain ⟨m, rfl⟩ := hk
      exact ⟨m + 1, by ring⟩
    rw [h1, h2, hC.2 k hk, hC.2 (k + 2) hk2, zero_mul, zero_mul, add_zero]

private lemma ann_of_reduce (n : ℕ) (hn : 0 < n) (C : ℤ → Mat2) (hC : ESet n C)
    (K : Mat2) (C' : ℤ → Mat2) (hC' : ESet (n - 1) C')
    (heq : ∀ t : ℂ, t ≠ 0 → eval n C t * prim K t = eval (n - 1) C' t) :
    C (n : ℤ) * K = 0 ∧ C (-(n : ℤ)) * (1 - K) = 0 := by
  let D : ℤ → Mat2 := fun k => C (k - 1) * K + C (k + 1) * (1 - K) - C' k
  have hD : ∀ η : ℂ, ‖η‖ = 1 →
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), η ^ k • D k = 0 := by
    intro η hη
    have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hsub : Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) ⊆
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    have hC'sum : eval (n - 1) C' η =
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), η ^ k • C' k := by
      rw [eval]
      exact Finset.sum_subset hsub fun k _ hnot => by
        rw [Finset.mem_Icc] at hnot
        have hgt : ((n - 1 : ℕ) : ℤ) < |k| := by
          rcases le_or_gt 0 k with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        rw [hC'.1.1 k hgt, smul_zero]
    have hdiff : ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), η ^ k • D k =
        eval n C η * prim K η - eval (n - 1) C' η := by
      rw [eval_mul_prim_eq_sum n C hC.1.1 K η hη0, hC'sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_sub]
    rw [hdiff, heq η hη0, sub_self]
  have hD0 := mat_coeff_eq_zero_of_sum_Icc_eq_zero_on_circle (n + 1) D hD
  constructor
  · have hmem : ((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have h0 := hD0 ((n + 1 : ℕ) : ℤ) hmem
    dsimp only [D] at h0
    have hsub1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    have hadd1 : (n : ℤ) < |((n + 1 : ℕ) : ℤ) + 1| := by rw [abs_of_nonneg (by omega)]; omega
    have hc'0 : ((n - 1 : ℕ) : ℤ) < |((n + 1 : ℕ) : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
    rw [hsub1, hC.1.1 _ hadd1, hC'.1.1 _ hc'0, zero_mul, add_zero, sub_zero] at h0
    exact h0
  · have hmem : (-((n + 1 : ℕ) : ℤ)) ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have h0 := hD0 (-((n + 1 : ℕ) : ℤ)) hmem
    dsimp only [D] at h0
    have hadd1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    have hsub1 : (n : ℤ) < |-((n + 1 : ℕ) : ℤ) - 1| := by rw [abs_of_neg (by omega)]; omega
    have hc'0 : ((n - 1 : ℕ) : ℤ) < |-((n + 1 : ℕ) : ℤ)| := by rw [abs_of_neg (by omega)]; omega
    rw [hadd1, hC.1.1 _ hsub1, hC'.1.1 _ hc'0, zero_mul, zero_add, sub_zero] at h0
    exact h0

end HaahQSPPortInd

theorem solution (n : ℕ) (hn : 0 < n) (C : ℤ → Mat2)
    (hC : ESet n C) (hdeg : HasDegree n C) :
    ∃! K : Mat2, IsRankOneProj K ∧
      ∃ C' : ℤ → Mat2, ESet (n - 1) C' ∧
        ∀ t : ℂ, t ≠ 0 → eval n C t * prim K t = eval (n - 1) C' t := by
  obtain ⟨hdet_pos, hdet_neg⟩ := HaahQSPPortInd.det_leading_eq_zero n hn C hC.1
  have horth := HaahQSPPortInd.leading_orth n hn C hC.1
  rcases hdeg with hpos_ne | hneg_ne
  · set P := HaahQSPPortInd.projOfRankOne (C (n : ℤ))
    have hP : IsRankOneProj P := HaahQSPPortInd.isRankOneProj_projOfRankOne hpos_ne hdet_pos
    have hK : IsRankOneProj (1 - P) := HaahQSPPortInd.isRankOneProj_one_sub hP
    have hCK : C (n : ℤ) * (1 - P) = 0 := HaahQSPPortInd.mul_one_sub_projOfRankOne hpos_ne hdet_pos
    have hCneg : C (-(n : ℤ)) * (1 - (1 - P)) = 0 := by
      rw [sub_sub_cancel]
      have hadj : C (-(n : ℤ)) * (C (n : ℤ))ᴴ = 0 := by
        have h := congr_arg Matrix.conjTranspose horth
        simpa [Matrix.conjTranspose_mul] using h
      simp only [P, HaahQSPPortInd.projOfRankOne, Matrix.mul_smul, ← Matrix.mul_assoc, hadj,
        zero_mul, smul_zero]
    refine ⟨1 - P, ⟨hK, HaahQSPPortInd.reduce_of_ann n hn C hC (1 - P) hK hCK hCneg⟩, ?_⟩
    rintro K' ⟨hK', C', hC', heq'⟩
    have hann := (HaahQSPPortInd.ann_of_reduce n hn C hC K' C' hC' heq').1
    exact HaahQSPPortInd.eq_one_sub_projOfRankOne_of_mul_eq_zero hpos_ne hdet_pos hK' hann
  · set K := HaahQSPPortInd.projOfRankOne (C (-(n : ℤ)))
    have hK : IsRankOneProj K := HaahQSPPortInd.isRankOneProj_projOfRankOne hneg_ne hdet_neg
    have hCneg : C (-(n : ℤ)) * (1 - K) = 0 :=
      HaahQSPPortInd.mul_one_sub_projOfRankOne hneg_ne hdet_neg
    have hCK : C (n : ℤ) * K = 0 := by
      simp only [K, HaahQSPPortInd.projOfRankOne, Matrix.mul_smul, ← Matrix.mul_assoc, horth,
        zero_mul, smul_zero]
    refine ⟨K, ⟨hK, HaahQSPPortInd.reduce_of_ann n hn C hC K hK hCK hCneg⟩, ?_⟩
    rintro K' ⟨hK', C', hC', heq'⟩
    have hann := (HaahQSPPortInd.ann_of_reduce n hn C hC K' C' hC' heq').2
    have h1K' := HaahQSPPortInd.eq_one_sub_projOfRankOne_of_mul_eq_zero hneg_ne hdet_neg
      (HaahQSPPortInd.isRankOneProj_one_sub hK') hann
    have h := congr_arg (fun X : Mat2 => 1 - X) h1K'
    simpa [K] using h
