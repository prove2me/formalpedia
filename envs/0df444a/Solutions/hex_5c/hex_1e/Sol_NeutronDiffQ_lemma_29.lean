-- Prove2me | solution 1 for NeutronDiffQ.lemma_29
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:34:21.828394+00:00
-- url     : https://prove2.me/submissions/30f94786-76bb-4f08-b8c7-ec10432b1429

import Mathlib
import Definitions.hex_06.hex_52.Def_NeutronDiffQ_Overlap
import Definitions.hex_a6.hex_f3.Def_NeutronDiffQ_ChangeBasis
import Theorems.hex_1a.hex_ce.Thm_NeutronDiffQ_lemma_25
import Theorems.hex_1d.hex_c7.Thm_NeutronDiffQ_theorem_2
import Theorems.hex_f5.hex_22.Thm_NeutronDiffQ_theorem_3


open MeasureTheory
open scoped Matrix MatrixOrder

namespace L29A

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cont_spec (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

lemma hcfc_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  rw [← hA.cfc_eq, ← hA.cfc_eq, ← hA.cfc_eq, cfc_mul f g A (cont_spec A f) (cont_spec A g)]

lemma hcfc_id {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : hA.cfc (fun x => x) = A := by
  rw [← hA.cfc_eq]; exact cfc_id' ℝ A hA.isSelfAdjoint

lemma hcfc_const {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    hA.cfc (fun _ => c) = c • (1 : Matrix ι ι ℝ) := by
  rw [← hA.cfc_eq, cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

lemma hcfc_herm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [← hA.cfc_eq]; exact cfc_predicate f A

lemma hcfc_psd {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) : (hA.cfc f).PosSemidef := by
  rw [← hA.cfc_eq, ← Matrix.nonneg_iff_posSemidef]; exact cfc_nonneg hf

lemma hcfc_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x - g x) = hA.cfc f - hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq, ← hA.cfc_eq, cfc_sub f g A (cont_spec A f) (cont_spec A g)]

lemma hcfc_congr {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ)
    (h : ∀ x ∈ spectrum ℝ A, f x = g x) : hA.cfc f = hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq]; exact cfc_congr h

lemma herm_transpose {R : Matrix ι ι ℝ} (hR : R.IsHermitian) : Rᵀ = R := by
  have := hR.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma symm_dot {R : Matrix ι ι ℝ} (hR : R.IsHermitian) (x y : ι → ℝ) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (R *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, herm_transpose hR]

lemma psd_qf {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have := hM.dotProduct_mulVec_nonneg x
  simpa using this

lemma spec_nonneg_of_psd {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∀ x ∈ spectrum ℝ M, 0 ≤ x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hM.eigenvalues_nonneg j

lemma spec_pos_of_pd {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∀ x ∈ spectrum ℝ M, 0 < x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hM.eigenvalues_pos j

/-- The principal square root of a PSD matrix. -/
lemma msqrt_facts (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    (NeutronDiffQ.msqrt C).IsHermitian ∧ (NeutronDiffQ.msqrt C).PosSemidef ∧
      NeutronDiffQ.msqrt C * NeutronDiffQ.msqrt C = C := by
  have hS : NeutronDiffQ.msqrt C = hC.1.cfc Real.sqrt := by
    unfold NeutronDiffQ.msqrt; rw [dif_pos hC.1]
  rw [hS]
  refine ⟨hcfc_herm hC.1 _, hcfc_psd hC.1 _ (fun x _ => Real.sqrt_nonneg x), ?_⟩
  rw [hcfc_mul]
  refine (hcfc_congr hC.1 _ (fun x => x) fun x hx => ?_).trans (hcfc_id hC.1)
  exact Real.mul_self_sqrt (spec_nonneg_of_psd hC x hx)

/-- For PSD `S` and `d ≥ 0`, `d² ‖y‖² ≤ ‖(S + d) y‖²`. -/
lemma psd_add_bound (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (d : ℝ) (hd : 0 ≤ d) (y : ι → ℝ) :
    d ^ 2 * (y ⬝ᵥ y) ≤ ((S + d • (1 : Matrix ι ι ℝ)) *ᵥ y) ⬝ᵥ ((S + d • 1) *ᵥ y) := by
  have h1 : (S + d • (1 : Matrix ι ι ℝ)) *ᵥ y = S *ᵥ y + d • y := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h1]
  have h2 : 0 ≤ y ⬝ᵥ (S *ᵥ y) := psd_qf hS y
  have h3 : 0 ≤ (S *ᵥ y) ⬝ᵥ (S *ᵥ y) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e : (S *ᵥ y + d • y) ⬝ᵥ (S *ᵥ y + d • y) =
      (S *ᵥ y) ⬝ᵥ (S *ᵥ y) + 2 * d * (y ⬝ᵥ (S *ᵥ y)) + d ^ 2 * (y ⬝ᵥ y) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (S *ᵥ y) y]; ring
  rw [e]
  have : 0 ≤ 2 * d * (y ⬝ᵥ (S *ᵥ y)) := by positivity
  linarith

/-- Rayleigh lower bound by `eigMin`. -/
lemma qf_ge_eigMin {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    NeutronDiffQ.eigMin A * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  set c := NeutronDiffQ.eigMin A
  have hpsd : (A - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
    have e : A - c • (1 : Matrix ι ι ℝ) = hA.cfc (fun t => t - c) := by
      rw [hcfc_sub hA (fun t => t) (fun _ => c), hcfc_id, hcfc_const]
    rw [e]
    refine hcfc_psd hA _ fun t ht => ?_
    have : c ≤ t := csInf_le (Matrix.finite_real_spectrum (A := A)).bddBelow ht
    linarith
  have := psd_qf hpsd x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at this
  linarith

lemma dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma eigvec_ne_zero {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : ι) :
    (⇑(hM.eigenvectorBasis j) : ι → ℝ) ≠ 0 := by
  intro h
  have hn := (hM.eigenvectorBasis).orthonormal.1 j
  have : hM.eigenvectorBasis j = 0 := by
    ext i; exact congrFun h i
  rw [this, norm_zero] at hn
  exact zero_ne_one hn

/-- Variational bound for the top eigenvalue of `B⁻¹ C`. -/
lemma top_eig_bound (B Cm : Matrix ι ι ℝ) (hB : B.PosDef) (hC : Cm.PosSemidef) (k : ℝ)
    (hk : ∀ k', (∃ v : ι → ℝ, v ≠ 0 ∧ (B⁻¹ * Cm) *ᵥ v = k' • v) → k' ≤ k) (v : ι → ℝ) :
    v ⬝ᵥ (Cm *ᵥ v) ≤ k * (v ⬝ᵥ (B *ᵥ v)) := by
  have hBh := hB.1
  have hpos := spec_pos_of_pd hB
  set R := hBh.cfc (fun x => (Real.sqrt x)⁻¹) with hRdef
  set R' := hBh.cfc Real.sqrt with hR'def
  have hRR' : R * R' = 1 := by
    rw [hRdef, hR'def, hcfc_mul]
    refine (hcfc_congr hBh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hBh 1).trans (one_smul _ _))
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hR'R : R' * R = 1 := by
    rw [hRdef, hR'def, hcfc_mul]
    refine (hcfc_congr hBh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hBh 1).trans (one_smul _ _))
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hR'R' : R' * R' = B := by
    rw [hR'def, hcfc_mul]
    refine (hcfc_congr hBh _ (fun x => x) fun x hx => ?_).trans (hcfc_id hBh)
    exact Real.mul_self_sqrt (hpos x hx).le
  have hRR : R * R = B⁻¹ := by
    have h1 : B * (R * R) = 1 := by
      rw [← hR'R', mul_assoc, ← mul_assoc R' R R, hR'R, one_mul, hR'R]
    exact (Matrix.inv_eq_right_inv h1).symm
  have hRh : R.IsHermitian := hcfc_herm hBh _
  have hR'h : R'.IsHermitian := hcfc_herm hBh _
  set M := R * Cm * R with hMdef
  have hMh : M.IsHermitian := by
    have hCt := herm_transpose hC.1
    have hRt := herm_transpose hRh
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hMdef, Matrix.transpose_mul,
      Matrix.transpose_mul, hRt, hCt, mul_assoc]
  -- every eigenvalue of M is at most k
  have hspec : ∀ x ∈ spectrum ℝ M, x ≤ k := by
    intro x hx
    rw [hMh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    apply hk
    set w : ι → ℝ := ⇑(hMh.eigenvectorBasis j)
    have hw : M *ᵥ w = hMh.eigenvalues j • w := hMh.mulVec_eigenvectorBasis j
    refine ⟨R *ᵥ w, ?_, ?_⟩
    · intro h0
      apply eigvec_ne_zero hMh j
      have : R' *ᵥ (R *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hR'R, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this
      exact this.symm
    · rw [← hRR, Matrix.mulVec_mulVec, show R * R * Cm * R = R * M by
        rw [hMdef]; simp only [mul_assoc], ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  have hpsd : (k • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
    have e : k • (1 : Matrix ι ι ℝ) - M = hMh.cfc (fun t => k - t) := by
      rw [hcfc_sub hMh (fun _ => k) (fun t => t), hcfc_id, hcfc_const]
    rw [e]
    exact hcfc_psd hMh _ fun t ht => by linarith [hspec t ht]
  set y := R' *ᵥ v
  have hv : v = R *ᵥ y := by
    rw [Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
  have h1 : v ⬝ᵥ (Cm *ᵥ v) = y ⬝ᵥ (M *ᵥ y) := by
    conv_lhs => rw [hv]
    rw [symm_dot hRh, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMdef, mul_assoc]
  have h2 : v ⬝ᵥ (B *ᵥ v) = y ⬝ᵥ y := by
    rw [← hR'R', ← Matrix.mulVec_mulVec, ← symm_dot hR'h]
  have h3 := psd_qf hpsd y
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at h3
  rw [h1, h2]; linarith

/-- Cauchy–Schwarz for dot products. -/
lemma abs_dot_le (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  rw [← Real.sqrt_mul (dot_self_nonneg x)]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [dotProduct]
  calc (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := this
    _ = (∑ i, x i * x i) * ∑ i, y i * y i := by simp only [sq]

end L29A



open scoped Matrix Kronecker
open NeutronDiffQ

namespace L29B

/-- Sum over `Fin k` of a function supported on two natural indices. -/
lemma sum_fin_two_pts {k : ℕ} (f : Fin k → ℝ) (i j : ℕ) (hij : i ≠ j)
    (hf : ∀ b : Fin k, (b : ℕ) ≠ i → (b : ℕ) ≠ j → f b = 0) :
    ∑ b, f b = (if h : i < k then f ⟨i, h⟩ else 0) + (if h : j < k then f ⟨j, h⟩ else 0) := by
  have hsplit : ∀ b : Fin k, f b = (if (b : ℕ) = i then f b else 0) +
      (if (b : ℕ) = j then f b else 0) := by
    intro b
    by_cases hi : (b : ℕ) = i
    · simp [hi, hij]
    · by_cases hj : (b : ℕ) = j
      · simp [hi, hj, Ne.symm hij]
      · simp [hi, hj, hf b hi hj]
  have hone : ∀ i : ℕ, ∑ b : Fin k, (if (b : ℕ) = i then f b else 0) =
      (if h : i < k then f ⟨i, h⟩ else 0) := by
    intro i
    by_cases h : i < k
    · rw [dif_pos h, Finset.sum_eq_single ⟨i, h⟩]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ i := fun e => hb (Fin.ext e)
        simp [this]
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : (b : ℕ) ≠ i := fun e => h (e ▸ b.isLt)
      simp [this]
  rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib, hone, hone]

lemma R1D_support (n : ℕ) (t : Fin n) (s : Fin 2) (a : Fin (n - 1))
    (h : R1D n (t, s) a ≠ 0) : (t : ℕ) = a ∨ (t : ℕ) = (a : ℕ) + 1 := by
  by_contra hc
  push_neg at hc
  apply h
  simp only [R1D, if_neg hc.1, if_neg hc.2]

lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma R1D_abs_le (n : ℕ) (t : Fin n) (s : Fin 2) (a : Fin (n - 1)) :
    |R1D n (t, s) a| ≤ Real.sqrt (1 / (n : ℝ)) / 2 := by
  have hq : 0 ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_nonneg _
  have h3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hb : Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3) ≤ Real.sqrt (1 / (n : ℝ)) / 2 := by
    apply div_le_div_of_nonneg_left hq (by norm_num); linarith
  have hb0 : 0 ≤ Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3) := by
    have := sqrt3_pos; positivity
  have hq2 : (0 : ℝ) ≤ Real.sqrt (1 / (n : ℝ)) / 2 := by positivity
  simp only [R1D]
  split_ifs <;>
    first
    | (rw [abs_of_nonneg hb0]; exact hb)
    | (rw [abs_neg, abs_of_nonneg hb0]; exact hb)
    | (rw [abs_zero]; exact hq2)
    | (rw [abs_of_nonneg hq2])

/-- (R1) Column sums over the two corners of an interior cell. -/
lemma R1D_colsum (n : ℕ) (t : Fin n) (ht1 : 1 ≤ (t : ℕ)) (ht2 : (t : ℕ) + 2 ≤ n) (s : Fin 2) :
    ∑ b : Fin (n - 1), R1D n (t, s) b = if s = 0 then Real.sqrt (1 / (n : ℝ)) else 0 := by
  rw [sum_fin_two_pts _ (t : ℕ) ((t : ℕ) - 1) (by omega)]
  · rw [dif_pos (by omega : (t : ℕ) < n - 1), dif_pos (by omega : (t : ℕ) - 1 < n - 1)]
    have e1 : ((t : ℕ) - 1) + 1 = (t : ℕ) := by omega
    have hne : (t : ℕ) ≠ (t : ℕ) - 1 := by omega
    simp only [R1D, if_true, if_neg hne, e1]
    fin_cases s <;> simp <;> ring
  · intro b h1 h2
    by_contra hne
    rcases R1D_support n t s b hne with h | h
    · exact h1 h.symm
    · exact h2 (by omega)

/-- (R2) Row sums over the two cells adjacent to a node, `s = 0`. -/
lemma R1D_rowsum0 (n : ℕ) (a : Fin (n - 1)) :
    ∑ t : Fin n, R1D n (t, 0) a = Real.sqrt (1 / (n : ℝ)) := by
  rw [sum_fin_two_pts _ (a : ℕ) ((a : ℕ) + 1) (by omega)]
  · rw [dif_pos (by omega : (a : ℕ) < n), dif_pos (by omega : (a : ℕ) + 1 < n)]
    have hne : (a : ℕ) + 1 ≠ (a : ℕ) := by omega
    simp only [R1D, if_true, if_neg hne]
    simp
  · intro t h1 h2
    by_contra hne
    rcases R1D_support n t 0 a hne with h | h
    · exact h1 h
    · exact h2 h

lemma R1D_nonneg0 (n : ℕ) (t : Fin n) (a : Fin (n - 1)) : 0 ≤ R1D n (t, 0) a := by
  simp only [R1D]
  split_ifs <;> positivity

/-- (R5) -/
lemma R1D_abs_rowsum (n : ℕ) (a : Fin (n - 1)) :
    ∑ t : Fin n, ∑ s : Fin 2, |R1D n (t, s) a| ≤ 2 * Real.sqrt (1 / (n : ℝ)) := by
  rw [sum_fin_two_pts _ (a : ℕ) ((a : ℕ) + 1) (by omega)]
  · have hb : ∀ t : Fin n, ∑ s : Fin 2, |R1D n (t, s) a| ≤ Real.sqrt (1 / (n : ℝ)) := by
      intro t
      rw [Fin.sum_univ_two]
      have h0 := R1D_abs_le n t 0 a
      have h1 := R1D_abs_le n t 1 a
      linarith
    have hq : 0 ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_nonneg _
    split_ifs with h1 h2 h2
    · linarith [hb ⟨a, h1⟩, hb ⟨(a : ℕ) + 1, h2⟩]
    · linarith [hb ⟨a, h1⟩]
    · linarith [hb ⟨(a : ℕ) + 1, h2⟩]
    · linarith
  · intro t h1 h2
    refine Finset.sum_eq_zero fun s _ => ?_
    by_contra hne
    have hne' : R1D n (t, s) a ≠ 0 := fun h0 => hne (by rw [h0, abs_zero])
    rcases R1D_support n t s a hne' with h | h
    · exact h1 h
    · exact h2 h

lemma sum_ite_nat {k : ℕ} (i : ℕ) (c : ℝ) :
    ∑ b : Fin k, (if (b : ℕ) = i then c else 0) = if i < k then c else 0 := by
  by_cases h : i < k
  · rw [if_pos h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ i := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : (b : ℕ) ≠ i := fun e => h (e ▸ b.isLt)
    simp [this]

/-- (R6) -/
lemma R1D_abs_colsum (n : ℕ) (t : Fin n) (s : Fin 2) :
    ∑ b : Fin (n - 1), |R1D n (t, s) b| ≤ Real.sqrt (1 / (n : ℝ)) := by
  set q := Real.sqrt (1 / (n : ℝ))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hterm : ∀ b : Fin (n - 1), |R1D n (t, s) b| ≤
      (if (b : ℕ) = t then q / 2 else 0) + (if (b : ℕ) = (t : ℕ) - 1 then q / 2 else 0) := by
    intro b
    by_cases hne : R1D n (t, s) b = 0
    · rw [hne, abs_zero]; split_ifs <;> linarith
    · rcases R1D_support n t s b hne with h | h
      · rw [if_pos h.symm]
        have := R1D_abs_le n t s b
        split_ifs <;> linarith
      · rw [if_pos (by omega : (b : ℕ) = (t : ℕ) - 1)]
        have := R1D_abs_le n t s b
        split_ifs <;> linarith
  calc ∑ b : Fin (n - 1), |R1D n (t, s) b|
      ≤ ∑ b : Fin (n - 1), ((if (b : ℕ) = t then q / 2 else 0) +
          (if (b : ℕ) = (t : ℕ) - 1 then q / 2 else 0)) := Finset.sum_le_sum fun b _ => hterm b
    _ = (if (t : ℕ) < n - 1 then q / 2 else 0) + (if (t : ℕ) - 1 < n - 1 then q / 2 else 0) := by
        rw [Finset.sum_add_distrib, sum_ite_nat, sum_ite_nat]
    _ ≤ q := by split_ifs <;> linarith


lemma sum_prod3 {n : ℕ} (g : Fin 3 → Fin n → Fin 2 → ℝ) :
    ∑ p : Fin 3 → Fin n, ∑ s : Fin 3 → Fin 2, ∏ j, g j (p j) (s j) = ∏ j, ∑ t, ∑ σ, g j t σ := by
  symm
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sum]

lemma Th_apply (n : ℕ) (Q : (Fin 3 → Fin n) × (Fin 3 → Fin 2)) (m : Node 3 n) :
    Th n Q m = ∏ j, R1D n (Q.1 j, Q.2 j) (m j) := rfl

lemma Th_adj {n : ℕ} (Q : (Fin 3 → Fin n) × (Fin 3 → Fin 2)) (m : Node 3 n)
    (h0 : Th n Q m ≠ 0) (j : Fin 3) : (Q.1 j : ℕ) = m j ∨ (Q.1 j : ℕ) = (m j : ℕ) + 1 := by
  apply R1D_support n (Q.1 j) (Q.2 j) (m j)
  intro hz; apply h0
  rw [Th_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hz

/-- The node `m` sits at the lower corner of the cell `up m`. -/
def up {n : ℕ} (m : Node 3 n) : Fin 3 → Fin n :=
  fun j => ⟨(m j : ℕ) + 1, by have := (m j).isLt; omega⟩

/-- A node is clean for the cell function `F` if it is at distance `≥ 2h` from `∂Ω` and `F` is
constant on the `3 × 3 × 3` block of cells `p` with `m ≤ p ≤ m + 2`. -/
def Clean {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (m : Node 3 n) : Prop :=
  (∀ j, 1 ≤ (m j : ℕ) ∧ (m j : ℕ) + 3 ≤ n) ∧
  ∀ p : Fin 3 → Fin n, (∀ j, (m j : ℕ) ≤ (p j : ℕ) ∧ (p j : ℕ) ≤ (m j : ℕ) + 2) → F p = F (up m)

/-- `C_F x = Thᵀ (F ⊗ 1) Th x`. -/
noncomputable def CF {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (x : Node 3 n → ℝ) : Node 3 n → ℝ :=
  fun m => ∑ Q, Th n Q m * (F Q.1 * (Th n *ᵥ x) Q)

lemma rowsum_q (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1)) :
    ∑ t : Fin n, ∑ σ : Fin 2, R1D n (t, σ) a * (if σ = 0 then Real.sqrt (1 / (n : ℝ)) else 0) =
      1 / (n : ℝ) := by
  have hq2 : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (1 / (n : ℝ)) = 1 / n :=
    Real.mul_self_sqrt (by positivity)
  simp only [Fin.sum_univ_two, eq_self_iff_true, if_true,
    show ((1 : Fin 2) = 0) = False from by decide, if_false, mul_zero, add_zero]
  rw [← Finset.sum_mul, R1D_rowsum0, hq2]

lemma CF_clean {n : ℕ} (hn : 1 ≤ n) (F : (Fin 3 → Fin n) → ℝ) (m : Node 3 n) (hm : Clean F m)
    (x : Node 3 n → ℝ) (x0 : ℝ)
    (hx : ∀ m' : Node 3 n, (∀ j, (m j : ℕ) ≤ (m' j : ℕ) + 1 ∧ (m' j : ℕ) ≤ (m j : ℕ) + 1) →
      x m' = x0) :
    CF F x m = F (up m) * x0 * (1 / (n : ℝ)) ^ 3 := by
  unfold CF
  set q := Real.sqrt (1 / (n : ℝ)) with hqdef
  have hterm : ∀ Q : (Fin 3 → Fin n) × (Fin 3 → Fin 2),
      Th n Q m * (F Q.1 * (Th n *ᵥ x) Q) =
        F (up m) * x0 * (Th n Q m * ∏ j, (if Q.2 j = 0 then q else 0)) := by
    intro Q
    by_cases h0 : Th n Q m = 0
    · rw [h0]; ring
    · have hadj := Th_adj Q m h0
      have hF : F Q.1 = F (up m) := hm.2 Q.1 (fun j => by rcases hadj j with h | h <;> omega)
      have hTx : (Th n *ᵥ x) Q = x0 * ∏ j, (if Q.2 j = 0 then q else 0) := by
        have e1 : (Th n *ᵥ x) Q = ∑ m', Th n Q m' * x0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun m' _ => ?_
          by_cases h1 : Th n Q m' = 0
          · rw [h1, zero_mul, zero_mul]
          · congr 1
            apply hx
            intro j
            have h2 := Th_adj Q m' h1 j
            rcases hadj j with h | h <;> rcases h2 with h' | h' <;> omega
        rw [e1, ← Finset.sum_mul, mul_comm]
        congr 1
        simp only [Th_apply]
        rw [← Fintype.prod_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 := (hm.1 j).1
        have h2 := (hm.1 j).2
        exact R1D_colsum n (Q.1 j) (by rcases hadj j with h | h <;> omega)
          (by rcases hadj j with h | h <;> omega) (Q.2 j)
      rw [hF, hTx]; ring
  rw [Finset.sum_congr rfl fun Q _ => hterm Q, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Th_apply, ← Finset.prod_mul_distrib]
  rw [sum_prod3 (fun j t σ => R1D n (t, σ) (m j) * if σ = 0 then q else 0)]
  simp only [hqdef, rowsum_q n hn]
  simp

lemma CF_bound {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (K : ℝ) (hF : ∀ p, |F p| ≤ K)
    (x : Node 3 n → ℝ) (hx : ∀ m', |x m'| ≤ 1) (m : Node 3 n) :
    |CF F x m| ≤ 8 * K * (1 / (n : ℝ)) ^ 3 := by
  unfold CF
  set q := Real.sqrt (1 / (n : ℝ)) with hqdef
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q * q = 1 / n := Real.mul_self_sqrt (by positivity)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hF (fun _ => ⟨0, by
    by_contra h; push_neg at h
    exact absurd (m 0).isLt (by omega)⟩))
  have hTx : ∀ Q, |(Th n *ᵥ x) Q| ≤ q ^ 3 := by
    intro Q
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ m', Th n Q m' * x m'| ≤ ∑ m', |Th n Q m' * x m'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m', |Th n Q m'| := Finset.sum_le_sum fun m' _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx m')
      _ = ∏ j, ∑ b, |R1D n (Q.1 j, Q.2 j) b| := by
          simp only [Th_apply, Finset.abs_prod]
          exact (Fintype.prod_sum (fun (j : Fin 3) (b : Fin (n - 1)) =>
            |R1D n (Q.1 j, Q.2 j) b|)).symm
      _ ≤ ∏ _j : Fin 3, q := Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun b _ =>
          abs_nonneg _) (fun j _ => R1D_abs_colsum n (Q.1 j) (Q.2 j))
      _ = q ^ 3 := by simp
  calc |∑ Q, Th n Q m * (F Q.1 * (Th n *ᵥ x) Q)|
      ≤ ∑ Q, |Th n Q m * (F Q.1 * (Th n *ᵥ x) Q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q, |Th n Q m| * (K * q ^ 3) := Finset.sum_le_sum fun Q _ => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hF _) (hTx Q) (abs_nonneg _) hK)
          (abs_nonneg _)
    _ = (K * q ^ 3) * ∏ j, ∑ t, ∑ σ, |R1D n (t, σ) (m j)| := by
        rw [← Finset.sum_mul, mul_comm, Fintype.sum_prod_type]
        congr 1
        simp only [Th_apply, Finset.abs_prod]
        exact sum_prod3 (fun j t σ => |R1D n (t, σ) (m j)|)
    _ ≤ (K * q ^ 3) * ∏ _j : Fin 3, (2 * q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg
          fun σ _ => abs_nonneg _) (fun j _ => R1D_abs_rowsum n (m j))
    _ = 8 * K * (q * q) ^ 3 := by simp [Fin.prod_univ_three]; ring
    _ = 8 * K * (1 / (n : ℝ)) ^ 3 := by rw [hq2]

lemma P_clean {n : ℕ} (G : (Fin 3 → Fin n) → ℝ) (G0 : ℝ) (m : Node 3 n)
    (hG : ∀ p : Fin 3 → Fin n, (∀ j, (p j : ℕ) = m j ∨ (p j : ℕ) = (m j : ℕ) + 1) → G p = G0) :
    ∑ p, G p * Th n (p, 0) m = G0 * Real.sqrt (1 / (n : ℝ)) ^ 3 := by
  have hterm : ∀ p, G p * Th n (p, 0) m = G0 * ∏ j, R1D n (p j, 0) (m j) := by
    intro p
    by_cases h0 : Th n (p, 0) m = 0
    · rw [h0, mul_zero]
      rw [Th_apply] at h0
      simp only [Pi.zero_apply] at h0
      rw [h0, mul_zero]
    · rw [hG p (fun j => Th_adj (p, 0) m h0 j), Th_apply]
      simp
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum]
  congr 1
  rw [show (∑ p : Fin 3 → Fin n, ∏ j, R1D n (p j, 0) (m j)) = ∏ j, ∑ t, R1D n (t, 0) (m j) from
    (Fintype.prod_sum (fun (j : Fin 3) (t : Fin n) => R1D n (t, 0) (m j))).symm]
  simp only [R1D_rowsum0]
  simp

lemma P_bound {n : ℕ} (G : (Fin 3 → Fin n) → ℝ) (K : ℝ) (hG : ∀ p, |G p| ≤ K) (m : Node 3 n) :
    |∑ p, G p * Th n (p, 0) m| ≤ K * Real.sqrt (1 / (n : ℝ)) ^ 3 := by
  have hT : ∀ p, 0 ≤ Th n (p, 0) m := fun p => by
    rw [Th_apply]; exact Finset.prod_nonneg fun j _ => R1D_nonneg0 n _ _
  calc |∑ p, G p * Th n (p, 0) m| ≤ ∑ p, |G p * Th n (p, 0) m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, K * Th n (p, 0) m := Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_of_nonneg (hT p)]
        exact mul_le_mul_of_nonneg_right (hG p) (hT p)
    _ = K * ∏ j, ∑ t, R1D n (t, 0) (m j) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Fintype.prod_sum (fun (j : Fin 3) (t : Fin n) => R1D n (t, 0) (m j))).symm
    _ = K * Real.sqrt (1 / (n : ℝ)) ^ 3 := by simp only [R1D_rowsum0]; simp

end L29B



open MeasureTheory
open scoped Matrix Kronecker

open NeutronDiffQ

namespace L29C
theorem poly_int (a b c0 c1 c2 : ℝ) : ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp [integral_pow]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _


/-! ### Cells -/

lemma coord_measurable (i : Fin 3) : Measurable (fun x : E3 => x i) :=
  (by fun_prop : Continuous (fun x : E3 => x i)).measurable

lemma measurableSet_box (I : Fin 3 → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {x : E3 | ∀ i, x i ∈ I i} := by
  have : {x : E3 | ∀ i, x i ∈ I i} = ⋂ i, (fun x : E3 => x i) ⁻¹' (I i) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i => coord_measurable i (hI i)

lemma measurableSet_Omega : MeasurableSet Omega := by
  have : Omega = {x : E3 | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [Omega, openUnitCube]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma measurableSet_openCell (n : ℕ) (p : Fin 3 → Fin n) : MeasurableSet (openCell n p) := by
  have : openCell n p = {x : E3 | ∀ i, x i ∈ Set.Ioo ((p i : ℝ) / n) (((p i : ℝ) + 1) / n)} := by
    ext x; simp [openCell]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma openCell_sub_Omega (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) : openCell n p ⊆ Omega := by
  intro x hx i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := hx i
  have hp : ((p i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (p i).isLt
  constructor
  · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hnpos.le) h1
  · calc x i < (((p i : ℕ) : ℝ) + 1) / n := h2
      _ ≤ 1 := by rw [div_le_one hnpos]; exact hp

lemma openCell_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (openCell n)) := by
  intro p q hpq
  show Disjoint (openCell n p) (openCell n q)
  rw [Set.disjoint_left]
  intro x hxp hxq
  apply hpq
  funext i
  obtain ⟨a1, a2⟩ := hxp i
  obtain ⟨b1, b2⟩ := hxq i
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (p i).isLt (by omega)
    · exact_mod_cast h
  rw [div_lt_iff₀ hnpos] at a1 b1
  rw [lt_div_iff₀ hnpos] at a2 b2
  have h1 : ((p i : ℕ) : ℝ) < (q i : ℕ) + 1 := by linarith
  have h2 : ((q i : ℕ) : ℝ) < (p i : ℕ) + 1 := by linarith
  have h1' : (p i : ℕ) < (q i : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (q i : ℕ) < (p i : ℕ) + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

lemma hyperplane_null (i : Fin 3) (c : ℝ) : volume {x : E3 | x i = c} = 0 := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : {x : E3 | x i = c} = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      {y : Fin 3 → ℝ | y i = c} := by
    ext x; simp
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)), volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c

lemma Omega_ae_cells (n : ℕ) (hn : 1 ≤ n) :
    Omega =ᵐ[volume] ⋃ p : Fin 3 → Fin n, openCell n p := by
  rw [ae_eq_set]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply measure_mono_null (t := ⋃ i : Fin 3, ⋃ j : Fin (n + 1), {x : E3 | x i = (j : ℝ) / n})
    · rintro x ⟨hxΩ, hxc⟩
      by_contra hcon
      apply hxc
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hcon
      have h0 : ∀ i, 0 ≤ (n : ℝ) * x i := fun i => mul_nonneg hnpos.le (hxΩ i).1.le
      have hlt : ∀ i, ⌊(n : ℝ) * x i⌋₊ < n := fun i => by
        rw [Nat.floor_lt (h0 i)]
        have := (hxΩ i).2
        nlinarith
      refine Set.mem_iUnion.mpr ⟨fun i => ⟨⌊(n : ℝ) * x i⌋₊, hlt i⟩, fun i => ⟨?_, ?_⟩⟩
      · have hle := Nat.floor_le (h0 i)
        have hne : ((⌊(n : ℝ) * x i⌋₊ : ℕ) : ℝ) ≠ (n : ℝ) * x i := by
          intro h
          apply hcon i ⟨⌊(n : ℝ) * x i⌋₊, by have := hlt i; omega⟩
          simp only
          rw [h]; field_simp
        have hlt' : ((⌊(n : ℝ) * x i⌋₊ : ℕ) : ℝ) < (n : ℝ) * x i := lt_of_le_of_ne hle hne
        simp only
        rw [div_lt_iff₀ hnpos]; linarith
      · have := Nat.lt_floor_add_one ((n : ℝ) * x i)
        simp only
        rw [lt_div_iff₀ hnpos]; linarith
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j => hyperplane_null i _
  · rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun p => openCell_sub_Omega n hn p)]
    simp

lemma integral_cells (n : ℕ) (hn : 1 ≤ n) (F : E3 → ℝ) (hF : IntegrableOn F Omega) :
    ∫ x in Omega, F x = ∑ p : Fin 3 → Fin n, ∫ x in openCell n p, F x := by
  rw [setIntegral_congr_set (Omega_ae_cells n hn)]
  exact integral_iUnion_fintype (measurableSet_openCell n) (openCell_disjoint n)
    fun p => hF.mono_set (openCell_sub_Omega n hn p)


/-! ### Integrals over one cell -/

noncomputable def loc (n p a : ℕ) (t : ℝ) : ℝ :=
  if a = p then (n : ℝ) * t - p else if a + 1 = p then (p : ℝ) + 1 - (n : ℝ) * t else 0

lemma hat_on_cell (n p a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Icc ((p : ℝ) / n) (((p : ℝ) + 1) / n)) : hat n (a + 1) t = loc n p a t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ hnpos] at h1
  rw [le_div_iff₀ hnpos] at h2
  have h1' : (p : ℝ) ≤ n * t := by linarith
  have h2' : (n : ℝ) * t ≤ p + 1 := by linarith
  unfold hat loc
  push_cast
  split_ifs with ha hb
  · subst ha
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · have : (a : ℝ) + 1 = p := by exact_mod_cast hb
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; linarith
  · apply max_eq_left
    rcases Nat.lt_or_ge a p with h | h
    · have : a + 1 < p := by omega
      have : (a : ℝ) + 1 + 1 ≤ p := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : p < a := by omega
      have : (p : ℝ) + 1 ≤ a := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith


lemma Omega_sub : Omega ⊆ closedCube := by
  intro x hx i
  exact ⟨(hx i).1.le, (hx i).2.le⟩

lemma volume_Omega : volume Omega ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : Omega = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [Omega, openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma region_meas (data : NeutronData) (r : Fin data.z) : MeasurableSet (data.region r) := by
  obtain ⟨I, hI, hreg⟩ := data.region_cuboid r
  rw [hreg]
  exact measurableSet_box I fun i => (hI i).1.measurableSet

lemma aesm_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    AEStronglyMeasurable f (volume.restrict Omega) := by
  classical
  let cval : Fin data.z → ℝ := fun r => if h : (data.region r).Nonempty then f h.some else 0
  let g : E3 → ℝ := fun x => ∑ r, (data.region r).indicator (fun _ => cval r) x
  have hg : Measurable g := Finset.measurable_sum _ fun r _ =>
    (measurable_const.indicator (region_meas data r))
  have heq : ∀ x ∈ Omega, g x = f x := by
    intro x hx
    have hxc : x ∈ closedCube := Omega_sub hx
    rw [← data.region_cover] at hxc
    obtain ⟨r0, hr0⟩ := Set.mem_iUnion.mp hxc
    simp only [g]
    rw [Finset.sum_eq_single r0]
    · rw [Set.indicator_of_mem hr0]
      simp only [cval]
      rw [dif_pos ⟨x, hr0⟩]
      exact hf r0 _ (Set.Nonempty.some_mem _) x hr0
    · intro r _ hr
      apply Set.indicator_of_notMem
      intro hxr
      exact Set.disjoint_left.mp (data.region_disjoint hr) hxr hr0
    · simp
  exact (hg.aestronglyMeasurable).congr (ae_restrict_of_forall_mem measurableSet_Omega heq)

lemma bounded_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    ∃ K, ∀ x ∈ closedCube, |f x| ≤ K := by
  have hfin : (f '' closedCube).Finite := by
    have : f '' closedCube ⊆ ⋃ r, f '' data.region r := by
      rw [← data.region_cover, Set.image_iUnion]
    refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
    apply Set.Subsingleton.finite
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hf r x hx y hy
  obtain ⟨U, hU⟩ := hfin.bddAbove
  obtain ⟨L, hL⟩ := hfin.bddBelow
  refine ⟨max U (-L), fun x hx => ?_⟩
  have h1 := hU ⟨x, hx, rfl⟩
  have h2 := hL ⟨x, hx, rfl⟩
  rw [abs_le]
  constructor
  · have := le_max_right U (-L); linarith
  · have := le_max_left U (-L); linarith

lemma hat_nonneg (n m : ℕ) (r : ℝ) : 0 ≤ hat n m r := le_max_left _ _

lemma hat_le_one (n m : ℕ) (r : ℝ) : hat n m r ≤ 1 := by
  unfold hat
  apply max_le (by norm_num)
  linarith [abs_nonneg ((n : ℝ) * r - m)]

lemma nodal_nonneg (n : ℕ) (m : Node 3 n) (x : E3) : 0 ≤ nodal 3 n m x :=
  Finset.prod_nonneg fun i _ => hat_nonneg _ _ _

lemma nodal_le_one (n : ℕ) (m : Node 3 n) (x : E3) : nodal 3 n m x ≤ 1 :=
  Finset.prod_le_one (fun i _ => hat_nonneg _ _ _) (fun i _ => hat_le_one _ _ _)

lemma nodal_cont (n : ℕ) (m : Node 3 n) : Continuous (nodal 3 n m) := by
  unfold nodal hat; fun_prop

lemma int_wt (n : ℕ) (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega))
    (K : ℝ) (hK : ∀ x ∈ Omega, |wt x| ≤ K) (u m : Node 3 n) :
    IntegrableOn (fun x => wt x * nodal 3 n u x * nodal 3 n m x) Omega := by
  have hmeas : AEStronglyMeasurable (fun x => wt x * nodal 3 n u x * nodal 3 n m x)
      (volume.restrict Omega) :=
    (hwt.mul (nodal_cont n u).aestronglyMeasurable).mul (nodal_cont n m).aestronglyMeasurable
  have h : IntegrableOn (fun x => wt x * nodal 3 n u x * nodal 3 n m x) Set.univ
      (volume.restrict Omega) := by
    refine Measure.integrableOn_of_bounded (M := K) ?_ hmeas ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact volume_Omega
    · rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (nodal_nonneg n u x),
        abs_of_nonneg (nodal_nonneg n m x)]
      have h1 := hK x hx
      have hu1 := nodal_le_one n u x
      have hm0 := nodal_nonneg n m x
      have hm1 := nodal_le_one n m x
      calc |wt x| * nodal 3 n u x * nodal 3 n m x ≤ |wt x| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)) hm1 hm0 (by positivity)
        _ = |wt x| := by ring
        _ ≤ K := h1
  simpa [IntegrableOn, Measure.restrict_univ] using h

lemma center_mem (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) :
    (WithLp.toLp 2 fun i => ((p i : ℝ) + 1 / 2) / n : E3) ∈ openCell n p := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  intro i
  simp only [PiLp.toLp_apply]
  constructor
  · apply div_lt_div_of_pos_right (by linarith) hnpos
  · apply div_lt_div_of_pos_right (by linarith) hnpos

/-- The main identity, for a coefficient constant on regions and on open cells. -/

lemma cell_int1 (n : ℕ) (p : Fin 3 → Fin n) (m : Node 3 n) :
    ∫ x in openCell n p, nodal 3 n m x =
      ∏ i, ∫ t in Set.Ioo ((p i : ℝ) / n) (((p i : ℝ) + 1) / n), hat n ((m i : ℕ) + 1) t := by
  unfold nodal
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : openCell n p = WithLp.ofLp ⁻¹'
      (Set.pi Set.univ fun i => Set.Ioo ((p i : ℝ) / n) (((p i : ℝ) + 1) / n)) := by
    ext x; simp [openCell]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => ∏ i, hat n ((m i : ℕ) + 1) (y i)) _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i y => hat n ((m i : ℕ) + 1) y)]

lemma hat_int1 (n : ℕ) (hn : 1 ≤ n) (P A : ℕ) :
    ∫ t in Set.Ioo ((P : ℝ) / n) (((P : ℝ) + 1) / n), hat n (A + 1) t =
      if A = P ∨ A + 1 = P then 1 / (2 * (n : ℝ)) else 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (P : ℝ) / n ≤ ((P : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hnpos.le
  have e0 : ∫ t in Set.Ioo ((P : ℝ) / n) (((P : ℝ) + 1) / n), hat n (A + 1) t =
      ∫ t in ((P : ℝ) / n)..(((P : ℝ) + 1) / n), loc n P A t := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact hat_on_cell n P A hn t ⟨ht.1.le, ht.2⟩
  rw [e0]
  have hP : ∀ c0 c1 : ℝ, ∫ t in ((P : ℝ) / n)..(((P : ℝ) + 1) / n), (c0 + c1 * t + 0 * t ^ 2) =
      c0 * (1 / n) + c1 * ((2 * P + 1) / n ^ 2) / 2 := by
    intro c0 c1; rw [poly_int]; field_simp; ring
  by_cases ha : A = P
  · have e : ∀ t, loc n P A t = (-(P : ℝ)) + n * t + 0 * t ^ 2 := by
      intro t; simp only [loc, if_pos ha]; ring
    simp only [e, hP, if_pos (Or.inl ha)]
    field_simp; ring
  · by_cases ha' : A + 1 = P
    · have e : ∀ t, loc n P A t = ((P : ℝ) + 1) + (-(n : ℝ)) * t + 0 * t ^ 2 := by
        intro t; simp only [loc, if_neg ha, if_pos ha']; ring
      simp only [e, hP, if_pos (Or.inr ha')]
      field_simp; ring
    · have e : ∀ t, loc n P A t = 0 + 0 * t + 0 * t ^ 2 := by
        intro t; simp only [loc, if_neg ha, if_neg ha']; ring
      simp only [e, hP, if_neg (not_or.mpr ⟨ha, ha'⟩)]
      ring

lemma R1D_zero_eq (n : ℕ) (p : Fin n) (a : Fin (n - 1)) :
    R1D n (p, 0) a = if (a : ℕ) = p ∨ (a : ℕ) + 1 = p then Real.sqrt (1 / (n : ℝ)) / 2 else 0 := by
  simp only [R1D]
  by_cases h1 : (p : ℕ) = a
  · rw [if_pos h1, if_pos (Or.inl h1.symm)]; simp
  · by_cases h2 : (p : ℕ) = (a : ℕ) + 1
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2.symm)]; simp
    · rw [if_neg h1, if_neg h2, if_neg]
      rintro (h | h)
      · exact h1 h.symm
      · exact h2 h.symm

lemma hat_cell1 (n : ℕ) (hn : 1 ≤ n) (p : Fin n) (a : Fin (n - 1)) :
    ∫ t in Set.Ioo ((p : ℝ) / n) (((p : ℝ) + 1) / n), hat n ((a : ℕ) + 1) t =
      Real.sqrt (1 / (n : ℝ)) * R1D n (p, 0) a := by
  rw [hat_int1 n hn p a, R1D_zero_eq]
  have hs : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (1 / (n : ℝ)) = 1 / n :=
    Real.mul_self_sqrt (by positivity)
  split_ifs
  · rw [mul_div_assoc', hs]; field_simp
  · simp

lemma int_w1 (n : ℕ) (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega))
    (K : ℝ) (hK : ∀ x ∈ Omega, |wt x| ≤ K) (m : Node 3 n) :
    IntegrableOn (fun x => wt x * nodal 3 n m x) Omega := by
  have hmeas : AEStronglyMeasurable (fun x => wt x * nodal 3 n m x) (volume.restrict Omega) :=
    hwt.mul (nodal_cont n m).aestronglyMeasurable
  have h : IntegrableOn (fun x => wt x * nodal 3 n m x) Set.univ (volume.restrict Omega) := by
    refine Measure.integrableOn_of_bounded (M := K) ?_ hmeas ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact volume_Omega
    · rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nodal_nonneg n m x)]
      have h1 := hK x hx
      have hm1 := nodal_le_one n m x
      calc |wt x| * nodal 3 n m x ≤ |wt x| * 1 :=
            mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
        _ = |wt x| := by ring
        _ ≤ K := h1
  simpa [IntegrableOn, Measure.restrict_univ] using h

lemma sqrt_nu_const (data : NeutronData) :
    ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r,
      Real.sqrt (data.nuSf x) = Real.sqrt (data.nuSf y) :=
  fun r x hx y hy => by rw [data.nuSf_const r x hx y hy]

lemma cell_const (data : NeutronData) (n : ℕ) (hn : IsAdmissible data n) :
    ∀ p, ∀ x ∈ openCell n p, data.nuSf x = cellValue data.nuSf n p :=
  fun p x hx => (hn.2 p x hx _ (center_mem n hn.1 p)).2.2

/-- `P_m = ∫_Ω √f φ_m` in terms of `T_h`. -/
lemma P_formula (data : NeutronData) (n : ℕ) (hn : IsAdmissible data n) (m : Node 3 n) :
    ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x =
      Real.sqrt (1 / (n : ℝ)) ^ 3 *
        ∑ p, Real.sqrt (cellValue data.nuSf n p) * Th n (p, 0) m := by
  have hn1 := hn.1
  obtain ⟨K, hK⟩ := bounded_of_const data (fun x => Real.sqrt (data.nuSf x)) (sqrt_nu_const data)
  rw [integral_cells n hn1 _ (int_w1 n _ (aesm_of_const data _ (sqrt_nu_const data)) K
    (fun x hx => hK x (Omega_sub hx)) m)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [setIntegral_congr_fun (measurableSet_openCell n p)
    (g := fun x => Real.sqrt (cellValue data.nuSf n p) * nodal 3 n m x)
    (fun x hx => by simp only; rw [cell_const data n hn p x hx])]
  rw [integral_const_mul, cell_int1]
  simp only [hat_cell1 n hn1, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show Th n (p, 0) m = ∏ i, R1D n (p i, 0) (m i) from rfl]
  ring

lemma theta_num (data : NeutronData) (n : ℕ) (u : Node 3 n → ℝ) :
    ∫ x in Omega, Real.sqrt (data.nuSf x) * feFun n u x =
      ∑ m, u m * ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x := by
  obtain ⟨K, hK⟩ := bounded_of_const data (fun x => Real.sqrt (data.nuSf x)) (sqrt_nu_const data)
  have hint := fun m => int_w1 n _ (aesm_of_const data _ (sqrt_nu_const data)) K
    (fun x hx => hK x (Omega_sub hx)) m
  have e : (fun x => Real.sqrt (data.nuSf x) * feFun n u x) =
      fun x => ∑ m, u m * (Real.sqrt (data.nuSf x) * nodal 3 n m x) := by
    ext x; unfold feFun; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [e, integral_finsetSum _ fun m _ => (hint m).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]

lemma nu_nonneg_Omega (data : NeutronData) : ∀ x ∈ Omega, 0 ≤ data.nuSf x :=
  fun x hx => data.nuSf_nonneg x (Omega_sub hx)

lemma theta_den (data : NeutronData) (n : ℕ) (u : Node 3 n → ℝ) :
    (eLpNorm (fun x => Real.sqrt (data.nuSf x) * feFun n u x) 2 (volume.restrict Omega)).toReal =
      Real.sqrt (u ⬝ᵥ (fissionMat data n *ᵥ u)) := by
  haveI : IsFiniteMeasure (volume.restrict Omega) := isFiniteMeasure_restrict.mpr volume_Omega
  obtain ⟨K, hK⟩ := bounded_of_const data (fun x => Real.sqrt (data.nuSf x)) (sqrt_nu_const data)
  obtain ⟨K2, hK2⟩ := bounded_of_const data data.nuSf data.nuSf_const
  set g : E3 → ℝ := fun x => Real.sqrt (data.nuSf x) * feFun n u x with hg
  have hfe_cont : Continuous (feFun n u) := by
    unfold feFun; exact continuous_finset_sum _ fun m _ => continuous_const.mul (nodal_cont n m)
  have hgm : AEStronglyMeasurable g (volume.restrict Omega) :=
    (aesm_of_const data _ (sqrt_nu_const data)).mul hfe_cont.aestronglyMeasurable
  have hfe_bd : ∀ x, |feFun n u x| ≤ ∑ m, |u m| := by
    intro x; unfold feFun
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_of_nonneg (nodal_nonneg n m x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (nodal_le_one n m x)
  have hgL : MemLp g 2 (volume.restrict Omega) := by
    refine MemLp.of_bound hgm (K * ∑ m, |u m|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
    rw [Real.norm_eq_abs, hg, abs_mul]
    exact mul_le_mul (hK x (Omega_sub hx)) (hfe_bd x) (abs_nonneg _)
      ((abs_nonneg _).trans (hK x (Omega_sub hx)))
  rw [hgL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h2]
  have hint_eq : ∫ a in Omega, ‖g a‖ ^ (2 : ℝ) = ∫ a in Omega, data.nuSf a * feFun n u a ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Omega fun x hx => ?_
    simp only [hg, Real.norm_eq_abs]
    rw [Real.rpow_two, sq_abs, mul_pow, Real.sq_sqrt (nu_nonneg_Omega data x hx)]
  rw [hint_eq]
  have hwt : AEStronglyMeasurable data.nuSf (volume.restrict Omega) :=
    aesm_of_const data data.nuSf data.nuSf_const
  have hint2 := fun m m' => int_wt n data.nuSf hwt K2 (fun x hx => hK2 x (Omega_sub hx)) m m'
  have hq : ∫ a in Omega, data.nuSf a * feFun n u a ^ 2 = u ⬝ᵥ (fissionMat data n *ᵥ u) := by
    have e : (fun a => data.nuSf a * feFun n u a ^ 2) = fun a => ∑ m, ∑ m',
        u m * u m' * (data.nuSf a * nodal 3 n m a * nodal 3 n m' a) := by
      ext a; unfold feFun
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => by ring
    rw [e, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
      (hint2 m m').const_mul _]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun m' _ => (hint2 m m').const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [integral_const_mul]
    simp only [fissionMat]
    ring
  rw [hq]
  have hnn : 0 ≤ u ⬝ᵥ (fissionMat data n *ᵥ u) := by
    rw [← hq]
    exact setIntegral_nonneg measurableSet_Omega fun x hx =>
      mul_nonneg (nu_nonneg_Omega data x hx) (sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), Real.sqrt_eq_rpow, one_div]

end L29C



open MeasureTheory
open scoped Matrix
open NeutronDiffQ

namespace L29D

def up {n : ℕ} (m : Node 3 n) : Fin 3 → Fin n :=
  fun j => ⟨(m j : ℕ) + 1, by have := (m j).isLt; omega⟩

def Clean {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (m : Node 3 n) : Prop :=
  (∀ j, 1 ≤ (m j : ℕ) ∧ (m j : ℕ) + 3 ≤ n) ∧
  ∀ p : Fin 3 → Fin n, (∀ j, (m j : ℕ) ≤ (p j : ℕ) ∧ (p j : ℕ) ≤ (m j : ℕ) + 2) → F p = F (up m)

/-- The interval decomposition of a region. -/
noncomputable def ivl (data : NeutronData) (r : Fin data.z) : Fin 3 → Set ℝ :=
  Classical.choose (data.region_cuboid r)

lemma ivl_spec (data : NeutronData) (r : Fin data.z) :
    (∀ i, (ivl data r i).OrdConnected ∧ (interior (ivl data r i)).Nonempty) ∧
      data.region r = {x | ∀ i, x i ∈ ivl data r i} :=
  Classical.choose_spec (data.region_cuboid r)

/-- The finite set of interval endpoints. -/
noncomputable def endpts (data : NeutronData) : Finset ℝ :=
  (Finset.univ : Finset (Fin data.z × Fin 3 × Bool)).image
    fun q => if q.2.2 then sInf (ivl data q.1 q.2.1) else sSup (ivl data q.1 q.2.1)

lemma endpts_card (data : NeutronData) : (endpts data).card ≤ 6 * data.z := by
  unfold endpts
  refine (Finset.card_image_le).trans ?_
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

lemma ordConnected_endpoint (I : Set ℝ) (hI : I.OrdConnected) (x y : ℝ) (hx : x ∈ I)
    (hy : y ∉ I) : ∃ e, (e = sInf I ∨ e = sSup I) ∧ min x y ≤ e ∧ e ≤ max x y := by
  rcases lt_or_gt_of_ne (show y ≠ x from fun h => hy (h ▸ hx)) with h | h
  · have hlow : ∀ z ∈ I, y < z := by
      intro z hz
      by_contra hc
      push Not at hc
      exact hy (hI.out hz hx ⟨hc, h.le⟩)
    have hbdd : BddBelow I := ⟨y, fun z hz => (hlow z hz).le⟩
    refine ⟨sInf I, Or.inl rfl, ?_, ?_⟩
    · rw [min_eq_right h.le]
      exact le_csInf ⟨x, hx⟩ fun z hz => (hlow z hz).le
    · rw [max_eq_left h.le]
      exact csInf_le hbdd hx
  · have hup : ∀ z ∈ I, z < y := by
      intro z hz
      by_contra hc
      push Not at hc
      exact hy (hI.out hx hz ⟨h.le, hc⟩)
    have hbdd : BddAbove I := ⟨y, fun z hz => (hup z hz).le⟩
    refine ⟨sSup I, Or.inr rfl, ?_, ?_⟩
    · rw [min_eq_left h.le]
      exact le_csSup hbdd hx
    · rw [max_eq_right h.le]
      exact csSup_le ⟨x, hx⟩ fun z hz => (hup z hz).le

/-- The center of a cell. -/
noncomputable def ctr (n : ℕ) (p : Fin 3 → Fin n) : E3 :=
  WithLp.toLp 2 fun i => ((p i : ℝ) + 1 / 2) / n

lemma ctr_mem (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) : ctr n p ∈ closedCube := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  intro i
  simp only [ctr, PiLp.toLp_apply]
  have hp : ((p i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (p i).isLt
  constructor
  · positivity
  · rw [div_le_one hnpos]; linarith

/-- Two cells with different values: some endpoint lies between their centers. -/
lemma sep_endpoint (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (p p' : Fin 3 → Fin n)
    (hne : cellValue data.nuSf n p ≠ cellValue data.nuSf n p') :
    ∃ j : Fin 3, ∃ e ∈ endpts data,
      min ((ctr n p) j) ((ctr n p') j) ≤ e ∧ e ≤ max ((ctr n p) j) ((ctr n p') j) := by
  have hx := ctr_mem n hn p
  have hy := ctr_mem n hn p'
  rw [← data.region_cover] at hx hy
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r', hr'⟩ := Set.mem_iUnion.mp hy
  have hrr : r ≠ r' := by
    rintro rfl
    exact hne (data.nuSf_const r _ hr _ hr')
  have hyr : ctr n p' ∉ data.region r := fun h =>
    Set.disjoint_left.mp (data.region_disjoint hrr) h hr'
  have hspec := ivl_spec data r
  rw [hspec.2] at hr hyr
  simp only [Set.mem_setOf_eq, not_forall] at hr hyr
  obtain ⟨j, hj⟩ := hyr
  obtain ⟨e, he, h1, h2⟩ := ordConnected_endpoint _ (hspec.1 j).1 _ _ (hr j) hj
  refine ⟨j, e, ?_, h1, h2⟩
  unfold endpts
  rw [Finset.mem_image]
  rcases he with he | he
  · exact ⟨(r, j, true), Finset.mem_univ _, by simp [he]⟩
  · exact ⟨(r, j, false), Finset.mem_univ _, by simp [he]⟩

/-- The bad index set in one coordinate. -/
noncomputable def badSet (data : NeutronData) (n : ℕ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun a : Fin (n - 1) => (a : ℕ) = 0 ∨ n < (a : ℕ) + 3 ∨
    ∃ e ∈ endpts data, ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3

lemma not_clean_bad (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (m : Node 3 n)
    (hm : ¬ Clean (cellValue data.nuSf n) m) : ∃ j, m j ∈ badSet data n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Clean at hm
  simp only [not_and_or, not_forall] at hm
  rcases hm with ⟨j, hj⟩ | ⟨p, hp, hne⟩
  · refine ⟨j, ?_⟩
    unfold badSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with h | h
    · left; omega
    · right; left; omega
  · obtain ⟨j, e, he, h1, h2⟩ := sep_endpoint data n hn p (up m) hne
    refine ⟨j, ?_⟩
    unfold badSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    right; right
    refine ⟨e, he, ?_, ?_⟩
    · have hpj : ((m j : ℕ) : ℝ) ≤ (p j : ℕ) := by exact_mod_cast (hp j).1
      have hx : ((m j : ℕ) : ℝ) / n ≤ (ctr n p) j := by
        simp only [ctr, PiLp.toLp_apply]
        apply div_le_div_of_nonneg_right _ hnpos.le; linarith
      have hy : ((m j : ℕ) : ℝ) / n ≤ (ctr n (up m)) j := by
        simp only [ctr, PiLp.toLp_apply, up]
        apply div_le_div_of_nonneg_right _ hnpos.le; push_cast; linarith
      have : ((m j : ℕ) : ℝ) / n ≤ e := le_trans (le_min hx hy) h1
      rw [div_le_iff₀ hnpos] at this; linarith
    · have hpj : ((p j : ℕ) : ℝ) ≤ (m j : ℕ) + 2 := by exact_mod_cast (hp j).2
      have hx : (ctr n p) j ≤ (((m j : ℕ) : ℝ) + 3) / n := by
        simp only [ctr, PiLp.toLp_apply]
        apply div_le_div_of_nonneg_right _ hnpos.le; linarith
      have hy : (ctr n (up m)) j ≤ (((m j : ℕ) : ℝ) + 3) / n := by
        simp only [ctr, PiLp.toLp_apply, up]
        apply div_le_div_of_nonneg_right _ hnpos.le; push_cast; linarith
      have : e ≤ (((m j : ℕ) : ℝ) + 3) / n := le_trans h2 (max_le hx hy)
      rw [le_div_iff₀ hnpos] at this; linarith

lemma window_card (n : ℕ) (e : ℝ) :
    (Finset.univ.filter fun a : Fin (n - 1) =>
      ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3).card ≤ 4 := by
  set S := Finset.univ.filter fun a : Fin (n - 1) => ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3
  have hsub : S.map Fin.valEmbedding ⊆ Finset.Icc (⌊e * n⌋₊ - 3) ⌊e * n⌋₊ := by
    intro a ha
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S,
      Fin.valEmbedding_apply] at ha
    obtain ⟨b, ⟨h1, h2⟩, rfl⟩ := ha
    have h0 : 0 ≤ e * n := le_trans (Nat.cast_nonneg _) h1
    rw [Finset.mem_Icc]
    constructor
    · have h3 : (⌊e * n⌋₊ : ℝ) ≤ (b : ℕ) + 3 := (Nat.floor_le h0).trans h2
      have h4 : ⌊e * n⌋₊ ≤ (b : ℕ) + 3 := by exact_mod_cast h3
      omega
    · exact Nat.le_floor h1
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at this
  omega

lemma badSet_card (data : NeutronData) (n : ℕ) :
    (badSet data n).card ≤ 2 + 4 * (6 * data.z) := by
  unfold badSet
  have hsub : (Finset.univ.filter fun a : Fin (n - 1) => (a : ℕ) = 0 ∨ n < (a : ℕ) + 3 ∨
      ∃ e ∈ endpts data, ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3) ⊆
      (Finset.univ.filter fun a : Fin (n - 1) => (a : ℕ) = 0 ∨ n < (a : ℕ) + 3) ∪
      (endpts data).biUnion fun e => Finset.univ.filter fun a : Fin (n - 1) =>
        ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3 := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    rcases ha with h | h | ⟨e, he, h⟩
    · left; left; exact h
    · left; right; exact h
    · right; exact ⟨e, he, h⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (Finset.univ.filter fun a : Fin (n - 1) => (a : ℕ) = 0 ∨ n < (a : ℕ) + 3).card ≤ 2 := by
    have hs : (Finset.univ.filter fun a : Fin (n - 1) => (a : ℕ) = 0 ∨ n < (a : ℕ) + 3).map
        Fin.valEmbedding ⊆ {0, n - 2} := by
      intro a ha
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have := b.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := Finset.card_le_card hs
    rw [Finset.card_map] at this
    exact this.trans (Finset.card_le_two)
  have h2 : ((endpts data).biUnion fun e => Finset.univ.filter fun a : Fin (n - 1) =>
      ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3).card ≤ 4 * (6 * data.z) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ e ∈ endpts data, (Finset.univ.filter fun a : Fin (n - 1) =>
          ((a : ℕ) : ℝ) ≤ e * n ∧ e * n ≤ (a : ℕ) + 3).card
        ≤ ∑ _e ∈ endpts data, 4 := Finset.sum_le_sum fun e _ => window_card n e
      _ = 4 * (endpts data).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * (6 * data.z) := Nat.mul_le_mul_left _ (endpts_card data)
  omega

lemma coord_card (n : ℕ) (S : Finset (Fin (n - 1))) (j : Fin 3) :
    (Finset.univ.filter fun m : Node 3 n => m j ∈ S).card = S.card * (n - 1) ^ 2 := by
  have : (Finset.univ.filter fun m : Node 3 n => m j ∈ S) =
      Fintype.piFinset fun i => if i = j then S else Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · subst hi; exact h
      · exact Finset.mem_univ _
    · intro h
      have := h j
      simpa using this
  rw [this, Fintype.card_piFinset]
  fin_cases j <;> simp [Fin.prod_univ_three, Finset.card_univ, Fintype.card_fin] <;> ring

open Classical in
/-- The number of non-clean nodes is `O(n²)`. -/
lemma dirty_count (data : NeutronData) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    ((Finset.univ.filter fun m : Node 3 n => ¬ Clean (cellValue data.nuSf n) m).card : ℝ) ≤
      K * (n : ℝ) ^ 2 := by
  refine ⟨3 * (2 + 4 * (6 * data.z)), by positivity, fun n hn => ?_⟩
  have hsub : (Finset.univ.filter fun m : Node 3 n => ¬ Clean (cellValue data.nuSf n) m) ⊆
      Finset.univ.biUnion fun j : Fin 3 =>
        Finset.univ.filter fun m : Node 3 n => m j ∈ badSet data n := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨j, hj⟩ := not_clean_bad data n hn m hm
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨j, hj⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [coord_card] at hc
  have hb := badSet_card data n
  have hc2 : (Finset.univ.filter fun m : Node 3 n => ¬ Clean (cellValue data.nuSf n) m).card ≤
      3 * ((2 + 4 * (6 * data.z)) * (n - 1) ^ 2) := by
    refine hc.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  have hn1 : (n - 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le n 1) 2
  have hc3 : (Finset.univ.filter fun m : Node 3 n => ¬ Clean (cellValue data.nuSf n) m).card ≤
      3 * (2 + 4 * (6 * data.z)) * n ^ 2 := by
    refine hc2.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn1)
  exact_mod_cast hc3

end L29D



open MeasureTheory
open scoped Matrix

namespace L29E
open NeutronDiffQ HunterPDE.Shared




lemma multiIndexList_single {d : ℕ} (i : Fin d) :
    multiIndexList (Pi.single i 1 : Fin d → ℕ) = [i] := by
  unfold multiIndexList
  have h1 : ∀ j : Fin d, List.replicate ((Pi.single i 1 : Fin d → ℕ) j) j =
      if j = i then [j] else [] := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1]
  have key : ∀ L : List (Fin d), L.flatMap (fun j => if j = i then [j] else []) =
      List.replicate (L.count i) i := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, ih, List.count_cons]
      by_cases h : a = i
      · subst h; simp [List.replicate_succ]
      · simp [h]
  rw [key, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
  rfl

lemma multiDeriv_single {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    multiDeriv φ (Pi.single i 1) = fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  unfold multiDeriv
  rw [multiIndexList_single]
  rfl

/-- A Lipschitz function has the a.e. line derivative as weak derivative. -/
lemma hasWeakDeriv_lip {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {C : NNReal} (hf : LipschitzWith C f) (i : Fin d) :
    HasWeakDeriv Ω (Pi.single i 1) f (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    (hf.locallyIntegrable_lineDeriv _).locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφΩ⟩ := hφ
  obtain ⟨Cφ, hCφ⟩ := hφs.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have h1 : ∫ x in Ω, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x =
      ∫ x, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφΩ h)), mul_zero]
  have h2 : ∫ x in Ω, f x * multiDeriv φ (Pi.single i 1) x =
      ∫ x, f x * multiDeriv φ (Pi.single i 1) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [multiDeriv_single]
    have hx' : x ∉ tsupport φ := fun h => hx (hφΩ h)
    have : fderiv ℝ φ x = 0 := by
      have := (tsupport_fderiv_subset ℝ (f := φ)).mt hx'
      exact image_eq_zero_of_notMem_tsupport this
    simp [this]
  rw [h1, h2, hf.integral_lineDeriv_mul_eq hCφ hφc, multiDeriv_single]
  have h3 : ∀ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * f x =
      -(f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    rw [(hdiff x).lineDeriv_eq_fderiv, map_neg]; ring
  simp only [h3, integral_neg, Finset.sum_pi_single', Finset.mem_univ, if_true, pow_one]
  ring

/-- Weak derivatives are unique a.e. on an open set. -/
lemma weakDeriv_ae_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (α : Fin d → ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : HasWeakDeriv Ω α f g) :
    weakDeriv Ω α f =ᵐ[volume.restrict Ω] g := by
  have hex : ∃ g, HasWeakDeriv Ω α f g := ⟨g, hg⟩
  have hg' : HasWeakDeriv Ω α f (weakDeriv Ω α f) := by
    unfold weakDeriv; rw [dif_pos hex]; exact hex.choose_spec
  set g' := weakDeriv Ω α f
  have hint : ∀ (k : EuclideanSpace ℝ (Fin d) → ℝ), LocallyIntegrableOn k Ω volume →
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunction Ω φ →
      Integrable (fun x => k x * φ x) (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ∫ x in Ω, k x * φ x = ∫ x, k x * φ x := by
    intro k hk φ hφ
    obtain ⟨hφs, hφc, hφΩ⟩ := hφ
    have hK : IsCompact (tsupport φ) := hφc
    have hkK : IntegrableOn k (tsupport φ) := hk.integrableOn_compact_subset hφΩ hK
    have hprod : IntegrableOn (fun x => k x * φ x) (tsupport φ) :=
      hkK.mul_continuousOn hφs.continuous.continuousOn hK
    have hzero : ∀ x ∉ tsupport φ, k x * φ x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    refine ⟨hprod.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact hzero x (fun h => hx (hφΩ h))
  have h0 : ∀ᵐ x ∂volume, x ∈ Ω → (g' - g) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg'.2.1.sub hg.2.1)
    intro φ hφs hφc hφΩ
    have hφ : IsTestFunction Ω φ := ⟨hφs, hφc, hφΩ⟩
    have e1 := hg'.2.2 φ hφ
    have e2 := hg.2.2 φ hφ
    obtain ⟨i1, j1⟩ := hint g' hg'.2.1 φ hφ
    obtain ⟨i2, j2⟩ := hint g hg.2.1 φ hφ
    have : ∫ x, φ x • (g' - g) x = (∫ x, g' x * φ x) - ∫ x, g x * φ x := by
      calc ∫ x, φ x • (g' - g) x = ∫ x, (g' x * φ x - g x * φ x) := by
            congr 1; ext x; simp only [smul_eq_mul, Pi.sub_apply]; ring
        _ = (∫ x, g' x * φ x) - ∫ x, g x * φ x := integral_sub i1 i2
    rw [this, ← j1, ← j2, e1, e2, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  have := hx hxΩ
  simpa [sub_eq_zero] using this



/-- The 1D stiffness matrix `n · tridiag(-1, 2, -1)` on the `n-1` interior nodes. -/
noncomputable def T (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  fun a b => (n : ℝ) * (if a = b then 2 else if (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1
    then -1 else 0)

/-- Summation by parts for the second difference. -/
lemma sbp (V : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (V (k + 1) - V k) ^ 2 =
      ∑ a ∈ Finset.range N, V (a + 1) * (2 * V (a + 1) - V a - V (a + 2)) +
        (V 0 ^ 2 - V 0 * V 1 + V (N + 1) ^ 2 - V N * V (N + 1)) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- `(T v)_a = n (2 V(a+1) − V(a) − V(a+2))` for `v_a = V(a+1)`, `V 0 = V n = 0`. -/
lemma T_mulVec (n : ℕ) (V : ℕ → ℝ) (h0 : V 0 = 0) (hn : V n = 0) (a : Fin (n - 1)) :
    (T n *ᵥ fun b : Fin (n - 1) => V ((b : ℕ) + 1)) a =
      (n : ℝ) * (2 * V ((a : ℕ) + 1) - V a - V ((a : ℕ) + 2)) := by
  have ha := a.isLt
  simp only [Matrix.mulVec, dotProduct, T]
  have e : ∀ b : Fin (n - 1), (n : ℝ) * (if a = b then 2 else
      if (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1 then -1 else 0) * V ((b : ℕ) + 1) =
      (n : ℝ) * (2 * (if (b : ℕ) = a then V ((b : ℕ) + 1) else 0) -
        (if (b : ℕ) + 1 = a then V ((b : ℕ) + 1) else 0) -
        (if (b : ℕ) = (a : ℕ) + 1 then V ((b : ℕ) + 1) else 0)) := by
    intro b
    by_cases h1 : a = b
    · subst h1; simp; ring
    · have h1' : (b : ℕ) ≠ a := fun h => h1 (Fin.ext h.symm)
      by_cases h2 : (a : ℕ) = (b : ℕ) + 1
      · have h3 : ¬ ((b : ℕ) = (a : ℕ) + 1) := by omega
        simp only [eq_false h1, eq_false h1', eq_true h2.symm, eq_false h3, eq_true h2,
          true_or, if_true, if_false]
        ring
      · by_cases h3 : (b : ℕ) = (a : ℕ) + 1
        · have h2' : ¬ ((b : ℕ) + 1 = a) := fun h => h2 h.symm
          simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', eq_true h3,
            or_true, if_true, if_false]
          ring
        · have h2' : ¬ ((b : ℕ) + 1 = a) := fun h => h2 h.symm
          simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', eq_false h3,
            or_false, if_false]
          ring
  simp only [e]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b => if b = (a : ℕ) then V (b + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun b => if b + 1 = (a : ℕ) then V (b + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun b => if b = (a : ℕ) + 1 then V (b + 1) else 0)]
  rw [Finset.sum_ite_eq' (Finset.range (n - 1)) (a : ℕ), if_pos (Finset.mem_range.mpr ha)]
  have hA : ∑ b ∈ Finset.range (n - 1), (if b + 1 = (a : ℕ) then V (b + 1) else 0) = V a := by
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · rw [h, h0]
      exact Finset.sum_eq_zero fun b _ => by simp
    · rw [Finset.sum_eq_single ((a : ℕ) - 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
  have hB : ∑ b ∈ Finset.range (n - 1), (if b = (a : ℕ) + 1 then V (b + 1) else 0) =
      V ((a : ℕ) + 2) := by
    rw [Finset.sum_ite_eq' (Finset.range (n - 1)) ((a : ℕ) + 1)]
    split_ifs with h
    · rfl
    · have : (a : ℕ) + 2 = n := by simp at h; omega
      rw [this, hn]
  rw [hA, hB]


/-- Extension of `v` by the ghost values `V 0 = V n = 0`. -/
noncomputable def ext (n : ℕ) (v : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k < n then v ⟨k - 1, by omega⟩ else 0

lemma ext_zero (n : ℕ) (v : Fin (n - 1) → ℝ) : ext n v 0 = 0 := by simp [ext]

lemma ext_n (n : ℕ) (v : Fin (n - 1) → ℝ) : ext n v n = 0 := by simp [ext]

lemma ext_succ (n : ℕ) (v : Fin (n - 1) → ℝ) (a : Fin (n - 1)) : ext n v ((a : ℕ) + 1) = v a := by
  have := a.isLt
  simp only [ext]
  rw [dif_pos (by omega)]
  congr 1

lemma sum_v_sq (n : ℕ) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a ^ 2 = ∑ a ∈ Finset.range (n - 1), ext n v (a + 1) ^ 2 := by
  calc ∑ a, v a ^ 2 = ∑ a : Fin (n - 1), ext n v ((a : ℕ) + 1) ^ 2 := by simp only [ext_succ]
    _ = ∑ a ∈ Finset.range (n - 1), ext n v (a + 1) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun a => ext n v (a + 1) ^ 2) (n - 1)

lemma quad_T (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a * ∑ b, T n a b * v b =
      (n : ℝ) * ∑ k ∈ Finset.range n, (ext n v (k + 1) - ext n v k) ^ 2 := by
  have hv : v = fun b : Fin (n - 1) => ext n v ((b : ℕ) + 1) :=
    funext fun b => (ext_succ n v b).symm
  have key : ∀ a : Fin (n - 1), ∑ b, T n a b * v b =
      (n : ℝ) * (2 * ext n v ((a : ℕ) + 1) - ext n v a - ext n v ((a : ℕ) + 2)) := by
    intro a
    have := T_mulVec n (ext n v) (ext_zero n v) (ext_n n v) a
    rw [← hv] at this
    exact this
  simp only [key]
  have hva : ∀ a : Fin (n - 1), v a = ext n v ((a : ℕ) + 1) := fun a => (ext_succ n v a).symm
  simp only [hva]
  rw [Fin.sum_univ_eq_sum_range (fun a => ext n v (a + 1) * ((n : ℝ) *
    (2 * ext n v (a + 1) - ext n v a - ext n v (a + 2))))]
  have hs := sbp (ext n v) (n - 1)
  rw [show n - 1 + 1 = n by omega, ext_zero, ext_n] at hs
  rw [hs, mul_add, Finset.mul_sum]
  have hb : (0 : ℝ) ^ 2 - 0 * ext n v 1 + 0 ^ 2 - ext n v (n - 1) * 0 = 0 := by ring
  rw [hb, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma quad_lower (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    1 / (n : ℝ) * ∑ a, v a ^ 2 ≤ ∑ a, v a * ∑ b, T n a b * v b := by
  rw [quad_T n hn, sum_v_sq]
  set V := ext n v
  set E := ∑ k ∈ Finset.range n, (V (k + 1) - V k) ^ 2 with hE
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hpt : ∀ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ n * E := by
    intro j hj
    have hj' : j + 1 ≤ n := by simp at hj; omega
    have htel : V (j + 1) = ∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k) := by
      rw [Finset.sum_range_sub, show V 0 = 0 from ext_zero n v, sub_zero]
    rw [htel]
    calc (∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k)) ^ 2
        ≤ ((Finset.range (j + 1)).card : ℝ) * ∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * E := by
          rw [Finset.card_range]
          apply mul_le_mul (by exact_mod_cast hj') _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
            hnpos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj')
            fun k _ _ => sq_nonneg _
  have hsum : ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ (n : ℝ) * (n * E) := by
    calc ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ ∑ j ∈ Finset.range (n - 1), (n : ℝ) * E :=
          Finset.sum_le_sum hpt
      _ = ((n - 1 : ℕ) : ℝ) * (n * E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n * E) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le n 1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnpos]
  nlinarith

lemma quad_upper (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a * ∑ b, T n a b * v b ≤ 4 * (n : ℝ) * ∑ a, v a ^ 2 := by
  rw [quad_T n hn, sum_v_sq]
  set V := ext n v
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ∑ k ∈ Finset.range n, V (k + 1) ^ 2 = ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega, show V n = 0 from ext_n n v]
    simp
  have h2 : ∑ k ∈ Finset.range n, V k ^ 2 = ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ', show V 0 = 0 from ext_zero n v]
    simp
  have h3 : ∑ k ∈ Finset.range n, (V (k + 1) - V k) ^ 2 ≤
      ∑ k ∈ Finset.range n, (2 * V (k + 1) ^ 2 + 2 * V k ^ 2) :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (V (k + 1) + V k)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at h3
  nlinarith

lemma T_symm (n : ℕ) : (T n).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, T]
  by_cases h : b = a
  · subst h; rfl
  · have h' : a ≠ b := fun e => h e.symm
    simp only [h, h', if_false]
    congr 2
    exact propext or_comm

lemma T_eig (n : ℕ) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    T n *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      ((n : ℝ) * (2 - 2 * Real.cos θ)) • (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  funext a
  have h := T_mulVec n (fun k => Real.sin (k * θ)) (by simp) (by simpa using hθ) a
  rw [h, Pi.smul_apply, smul_eq_mul]
  have e1 : Real.sin (((a : ℕ) : ℝ) * θ) = Real.sin ((((a : ℕ) + 1 : ℕ) : ℝ) * θ - θ) := by
    congr 1; push_cast; ring
  have e2 : Real.sin ((((a : ℕ) + 2 : ℕ) : ℝ) * θ) =
      Real.sin ((((a : ℕ) + 1 : ℕ) : ℝ) * θ + θ) := by
    congr 1; push_cast; ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]
  ring

lemma mem_spectrum_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : v ≠ 0) (l : ℝ) (h : M *ᵥ v = l • v) : l ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hdet : (algebraMap ℝ (Matrix ι ι ℝ) l - M).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunit
    exact hunit.ne_zero
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self]



lemma hat_lip (n m : ℕ) : LipschitzWith (n : NNReal) (hat n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [hat, Real.dist_eq, NNReal.coe_natCast]
  calc |max 0 (1 - |(n : ℝ) * x - m|) - max 0 (1 - |(n : ℝ) * y - m|)|
      ≤ |(1 - |(n : ℝ) * x - m|) - (1 - |(n : ℝ) * y - m|)| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ = abs (|(n : ℝ) * y - m| - |(n : ℝ) * x - m|) := by congr 1; ring
    _ ≤ |((n : ℝ) * y - m) - ((n : ℝ) * x - m)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = n * |x - y| := by
        rw [show ((n : ℝ) * y - m) - ((n : ℝ) * x - m) = -((n : ℝ) * (x - y)) by ring, abs_neg,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]

lemma nodal1_eq (n : ℕ) (m : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)) :
    nodal 1 n m x = hat n ((m 0 : ℕ) + 1) (x 0) := by
  simp [nodal]

lemma nodal1_lip (n : ℕ) (m : Node 1 n) : LipschitzWith (n : NNReal) (nodal 1 n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [nodal1_eq, nodal1_eq]
  calc dist (hat n ((m 0 : ℕ) + 1) (x 0)) (hat n ((m 0 : ℕ) + 1) (y 0))
      ≤ n * dist (x 0) (y 0) := (hat_lip n _).dist_le_mul _ _
    _ ≤ n * dist x y := by
        apply mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y 0) (by positivity)

lemma lineDeriv1 (n : ℕ) (m : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)) :
    lineDeriv ℝ (nodal 1 n m) x (EuclideanSpace.single 0 1) = deriv (hat n ((m 0 : ℕ) + 1)) (x 0) := by
  unfold lineDeriv
  have : (fun t : ℝ => nodal 1 n m (x + t • EuclideanSpace.single 0 1)) =
      fun t => hat n ((m 0 : ℕ) + 1) (x 0 + t) := by
    funext t; rw [nodal1_eq]; simp
  rw [this, deriv_comp_const_add, add_zero]

lemma isOpen_cube (d : ℕ) : IsOpen (openUnitCube d) := by
  have : openUnitCube d = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp [openUnitCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)


/-- The hat function `φ_{a+1}` on the cell `[k/n, (k+1)/n]`. -/
noncomputable def loc (n p a : ℕ) (t : ℝ) : ℝ :=
  if a = p then (n : ℝ) * t - p else if a + 1 = p then (p : ℝ) + 1 - (n : ℝ) * t else 0

lemma hat_on_cell (n p a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Icc ((p : ℝ) / n) (((p : ℝ) + 1) / n)) : hat n (a + 1) t = loc n p a t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ hnpos] at h1
  rw [le_div_iff₀ hnpos] at h2
  have h1' : (p : ℝ) ≤ n * t := by linarith
  have h2' : (n : ℝ) * t ≤ p + 1 := by linarith
  unfold hat loc
  push_cast
  split_ifs with ha hb
  · subst ha
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · have : (a : ℝ) + 1 = p := by exact_mod_cast hb
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; linarith
  · apply max_eq_left
    rcases Nat.lt_or_ge a p with h | h
    · have : a + 1 < p := by omega
      have : (a : ℝ) + 1 + 1 ≤ p := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : p < a := by omega
      have : (p : ℝ) + 1 ≤ a := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith

/-- The slope of `φ_{a+1}` on the cell `k`. -/
noncomputable def slope (n a k : ℕ) : ℝ :=
  (n : ℝ) * ((if a = k then 1 else 0) - (if a + 1 = k then 1 else 0))

lemma deriv_hat_on_cell (n k a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n)) :
    deriv (hat n (a + 1)) t = slope n a k := by
  have hev : hat n (a + 1) =ᶠ[nhds t] loc n k a := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hat_on_cell n k a hn s hs
  rw [hev.deriv_eq]
  unfold loc slope
  by_cases h1 : a = k
  · subst h1
    simp only [if_true]
    have : a + 1 ≠ a := by omega
    simp only [this, if_false]
    rw [deriv_sub_const, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
  · by_cases h2 : a + 1 = k
    · simp only [h1, h2, if_false, if_true]
      rw [deriv_const_sub, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
    · simp only [h1, h2, if_false]
      simp

lemma hat_deriv_bound (n m : ℕ) (t : ℝ) : ‖deriv (hat n m) t‖ ≤ n := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) (hat_lip n m)
  simpa using this

lemma int_cell (n k a b : ℕ) (hn : 1 ≤ n) :
    ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t =
      1 / n * (slope n a k * slope n b k) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hnpos.le
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => slope n a k * slope n b k)
      (fun t ht => by simp only; rw [deriv_hat_on_cell n k a hn t ht,
        deriv_hat_on_cell n k b hn t ht]),
    setIntegral_const, Real.volume_real_Ioo_of_le hle, smul_eq_mul]
  congr 1
  field_simp
  ring

lemma int01 (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    ∫ t in Set.Ioo (0 : ℝ) 1, deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t =
      (n : ℝ) * (2 * (if a = b then 1 else 0) - (if b + 1 = a then 1 else 0) -
        (if b = a + 1 then 1 else 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t)
    (a := fun k : ℕ => (k : ℝ) / n) (n := n) (fun k _ => by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le)).mpr ?_
      refine Measure.integrableOn_of_bounded (M := (n : ℝ) * n) ?_ ?_ ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · exact ((measurable_deriv _).mul (measurable_deriv _)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul]
        exact mul_le_mul (hat_deriv_bound n _ t) (hat_deriv_bound n _ t) (norm_nonneg _)
          (by positivity))
  simp only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one] at hsum
  rw [div_self hnpos.ne'] at hsum
  rw [← hsum]
  simp only [int_cell n _ a b hn1, slope]
  -- the sum of slope products
  have hδ : ∀ (c : ℕ) (g : ℕ → ℝ), c < n →
      ∑ k ∈ Finset.range n, (if c = k then (1 : ℝ) else 0) * g k = g c := by
    intro c g hc
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hc)]
  have e : ∀ k, 1 / (n : ℝ) * ((n : ℝ) * ((if a = k then 1 else 0) - (if a + 1 = k then 1 else 0)) *
      ((n : ℝ) * ((if b = k then 1 else 0) - (if b + 1 = k then 1 else 0)))) =
      (n : ℝ) * ((if a = k then (1 : ℝ) else 0) * ((if b = k then 1 else 0) -
        (if b + 1 = k then 1 else 0)) - (if a + 1 = k then (1 : ℝ) else 0) *
        ((if b = k then 1 else 0) - (if b + 1 = k then 1 else 0))) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    hδ a (fun k => (if b = k then (1 : ℝ) else 0) - (if b + 1 = k then 1 else 0)) (by omega),
    hδ (a + 1) (fun k => (if b = k then (1 : ℝ) else 0) - (if b + 1 = k then 1 else 0)) (by omega)]
  congr 1
  by_cases h1 : a = b
  · subst h1; simp; norm_num
  · have h1' : b ≠ a := fun h => h1 h.symm
    by_cases h2 : b + 1 = a
    · have h3 : b ≠ a + 1 := by omega
      simp [h1, h1', h2, h3]
    · by_cases h3 : b = a + 1
      · simp [h1, h1', h2, h3]
      · have h4 : b + 1 ≠ a + 1 := by omega
        simp [h1, h1', h2, h3, h4]



lemma hat_abs_le (n m : ℕ) (r : ℝ) : |hat n m r| ≤ 1 := by
  have h0 : 0 ≤ hat n m r := le_max_left _ _
  have h1 : hat n m r ≤ 1 := by
    unfold hat; apply max_le (by norm_num); linarith [abs_nonneg ((n : ℝ) * r - m)]
  rw [abs_of_nonneg h0]; exact h1

lemma lip_mul {E : Type*} [PseudoMetricSpace E] (f g : E → ℝ) (Kf Kg : NNReal)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (hf1 : ∀ x, |f x| ≤ 1)
    (hg1 : ∀ x, |g x| ≤ 1) : LipschitzWith (Kf + Kg) (fun x => f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  have h1 : |f x * (g x - g y)| ≤ Kg * dist x y := by
    rw [abs_mul]
    calc |f x| * |g x - g y| ≤ 1 * |g x - g y| :=
          mul_le_mul_of_nonneg_right (hf1 x) (abs_nonneg _)
      _ = dist (g x) (g y) := by rw [one_mul, Real.dist_eq]
      _ ≤ Kg * dist x y := hg.dist_le_mul x y
  have h2 : |g y * (f x - f y)| ≤ Kf * dist x y := by
    rw [abs_mul]
    calc |g y| * |f x - f y| ≤ 1 * |f x - f y| :=
          mul_le_mul_of_nonneg_right (hg1 y) (abs_nonneg _)
      _ = dist (f x) (f y) := by rw [one_mul, Real.dist_eq]
      _ ≤ Kf * dist x y := hf.dist_le_mul x y
  calc |f x * (g x - g y) + g y * (f x - f y)| ≤ |f x * (g x - g y)| + |g y * (f x - f y)| :=
        abs_add_le _ _
    _ ≤ Kg * dist x y + Kf * dist x y := add_le_add h1 h2
    _ = ↑(Kf + Kg) * dist x y := by push_cast; ring

lemma coord_hat_lip (n k : ℕ) (j : Fin 3) :
    LipschitzWith (n : NNReal) (fun x : EuclideanSpace ℝ (Fin 3) => hat n k (x j)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (hat n k (x j)) (hat n k (y j)) ≤ n * dist (x j) (y j) := (hat_lip n k).dist_le_mul _ _
    _ ≤ n * dist x y := mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y j) (by positivity)

lemma nodal3_lip (n : ℕ) (m : Node 3 n) : ∃ C, LipschitzWith C (nodal 3 n m) := by
  have e : nodal 3 n m = fun x => (hat n ((m 0 : ℕ) + 1) (x 0) * hat n ((m 1 : ℕ) + 1) (x 1)) *
      hat n ((m 2 : ℕ) + 1) (x 2) := by
    funext x; simp [nodal, Fin.prod_univ_three]
  rw [e]
  have h01 := lip_mul _ _ _ _ (coord_hat_lip n ((m 0 : ℕ) + 1) 0) (coord_hat_lip n ((m 1 : ℕ) + 1) 1)
    (fun x => hat_abs_le _ _ _) (fun x => hat_abs_le _ _ _)
  refine ⟨_, lip_mul _ _ _ _ h01 (coord_hat_lip n ((m 2 : ℕ) + 1) 2) (fun x => ?_)
    (fun x => hat_abs_le _ _ _)⟩
  rw [abs_mul]
  have := hat_abs_le n ((m 0 : ℕ) + 1) (x 0)
  have := hat_abs_le n ((m 1 : ℕ) + 1) (x 1)
  nlinarith [abs_nonneg (hat n ((m 0 : ℕ) + 1) (x 0)), abs_nonneg (hat n ((m 1 : ℕ) + 1) (x 1))]

lemma lineDeriv3 (n : ℕ) (m : Node 3 n) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lineDeriv ℝ (nodal 3 n m) x (EuclideanSpace.single i 1) =
      ∏ j, (if j = i then deriv (hat n ((m j : ℕ) + 1)) (x j) else hat n ((m j : ℕ) + 1) (x j)) := by
  unfold lineDeriv
  set C := ∏ j ∈ Finset.univ.erase i, hat n ((m j : ℕ) + 1) (x j) with hC
  have e : (fun t : ℝ => nodal 3 n m (x + t • EuclideanSpace.single i 1)) =
      fun t => hat n ((m i : ℕ) + 1) (x i + t) * C := by
    funext t
    simp only [nodal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji]
  rw [e, deriv_mul_const_field, deriv_comp_const_add, add_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma transfer3 (F : Fin 3 → ℝ → ℝ) :
    ∫ x in openUnitCube 3, ∏ j, F j (x j) = ∏ j, ∫ t in Set.Ioo (0 : ℝ) 1, F j t := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : openUnitCube 3 = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => ∏ j, F j (y j)) _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod F]

lemma volume_cube : volume (openUnitCube 3) ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : openUnitCube 3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma int_prod3 (F : Fin 3 → ℝ → ℝ) (hF : ∀ j, Measurable (F j)) (K : ℝ)
    (hK : ∀ j t, |F j t| ≤ K) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) => ∏ j, F j (x j)) (openUnitCube 3) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 0)
  refine Measure.integrableOn_of_bounded (M := K ^ 3) volume_cube ?_ ?_
  · refine (Finset.measurable_prod _ fun j _ => (hF j).comp ?_).aestronglyMeasurable
    exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x j)).measurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ j, |F j (x j)| ≤ ∏ _j : Fin 3, K :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hK j (x j))
      _ = K ^ 3 := by simp

theorem poly_int (a b c0 c1 c2 : ℝ) : ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp [integral_pow]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem tent_cont : Continuous fun s : ℝ => max 0 (1 - |s|) := by fun_prop

/-- `∫ T(s) T(s + c)` for the unit tent `T`, integer shifts `c ∈ {-1, 0, 1}`. -/
theorem tent_int (c : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    ∫ s, max 0 (1 - |s|) * max 0 (1 - |s + c|) = if c = 0 then 2 / 3 else 1 / 6 := by
  have hcont : Continuous fun s : ℝ => max 0 (1 - |s|) * max 0 (1 - |s + c|) :=
    tent_cont.mul (tent_cont.comp (by fun_prop))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1) 1) (fun s hs => by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    have : 1 ≤ |s| := by
      rcases hs with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl h.le)
    rw [max_eq_left (by linarith), zero_mul]),
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  rcases hc with rfl | rfl | rfl
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 1 + 2 * x + 1 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [add_zero, abs_of_nonpos h2]
      rw [max_eq_right (by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 1 + (-2) * x + 1 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [add_zero, abs_of_nonneg h1]
      rw [max_eq_right (by linarith)]; ring), poly_int, poly_int]
    norm_num
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 0 + (-1) * x + (-1) * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonpos h2, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 0 + 0 * x + 0 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      rw [max_eq_left (show 1 - (x + 1) ≤ 0 by linarith)]; ring), poly_int, poly_int]
    norm_num
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 0 + 0 * x + 0 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonpos (by linarith : x + -1 ≤ 0)]
      rw [max_eq_left (show 1 - -(x + -1) ≤ 0 by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 0 + 1 * x + (-1) * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonneg h1, abs_of_nonpos (by linarith : x + -1 ≤ 0)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring), poly_int, poly_int]
    norm_num

/-- The 1D mass matrix entry `∫₀¹ φ_a φ_b`. -/
noncomputable def e1 (n a b : ℕ) : ℝ :=
  if a = b then 2 / 3 / n else if a + 1 = b ∨ b + 1 = a then 1 / 6 / n else 0

theorem hat_int (n a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    ∫ x in Set.Ioo (0 : ℝ) 1, hat n (a + 1) x * hat n (b + 1) x = e1 n a b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    have han : (a : ℝ) + 2 ≤ n := by exact_mod_cast ha
    have : 1 ≤ |(n : ℝ) * x - ((a + 1 : ℕ) : ℝ)| := by
      push_cast
      rcases hx with h | h
      · exact le_abs.2 (Or.inr (by nlinarith))
      · exact le_abs.2 (Or.inl (by nlinarith))
    simp only [hat]; rw [max_eq_left (by linarith), zero_mul])]
  simp only [hat]
  rw [Measure.integral_comp_mul_left (fun t => max 0 (1 - |t - ((a + 1 : ℕ) : ℝ)|) *
    max 0 (1 - |t - ((b + 1 : ℕ) : ℝ)|)) (n : ℝ)]
  rw [← integral_add_right_eq_self _ ((a + 1 : ℕ) : ℝ)]
  simp only [add_sub_cancel_right, abs_inv, abs_of_pos hn, smul_eq_mul]
  have hs : ∀ x : ℝ, x + ((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = x + ((a : ℝ) - b) := fun x => by
    push_cast; ring
  simp only [hs]
  unfold e1
  rcases lt_trichotomy a b with h | rfl | h
  · rcases Nat.lt_or_ge (a + 1) b with h' | h'
    · rw [if_neg (by omega), if_neg (by omega)]
      have hab : (a : ℝ) - b ≤ -2 := by
        have : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
        linarith
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_), mul_zero]
      by_cases hs : |s| < 1
      · have : 1 ≤ |s + (a - b)| := le_abs.2 (Or.inr (by linarith [(abs_lt.1 hs).2]))
        simp [max_eq_left (by linarith : 1 - |s + (a - b)| ≤ 0)]
      · simp [max_eq_left (by linarith : 1 - |s| ≤ 0)]
    · obtain rfl : b = a + 1 := by omega
      rw [if_neg (by omega), if_pos (Or.inl rfl), tent_int _ (by right; right; push_cast; ring),
        if_neg (by push_cast; norm_num)]
      field_simp
  · rw [if_pos rfl, sub_self, tent_int _ (Or.inl rfl), if_pos rfl]; field_simp
  · rcases Nat.lt_or_ge (b + 1) a with h' | h'
    · rw [if_neg (by omega), if_neg (by omega)]
      have hab : 2 ≤ (a : ℝ) - b := by
        have : (b : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : b + 2 ≤ a)
        linarith
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_), mul_zero]
      by_cases hs : |s| < 1
      · have : 1 ≤ |s + (a - b)| := le_abs.2 (Or.inl (by linarith [(abs_lt.1 hs).1]))
        simp [max_eq_left (by linarith : 1 - |s + (a - b)| ≤ 0)]
      · simp [max_eq_left (by linarith : 1 - |s| ≤ 0)]
    · obtain rfl : a = b + 1 := by omega
      rw [if_neg (by omega), if_pos (Or.inr rfl), tent_int _ (by right; left; push_cast; ring),
        if_neg (by push_cast; norm_num)]
      field_simp

lemma spec_in {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
  intro x hx
  rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  have hw := hherm.mulVec_eigenvectorBasis j
  have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
    have := (hherm.eigenvectorBasis).orthonormal.1 j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa using this
  have hq' : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
      hherm.eigenvalues j := by
    have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
        hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
    simp only [this]
    have : ∑ s, hherm.eigenvectorBasis j s *
        (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
        hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, hn, mul_one]
  have := hq (hherm.eigenvectorBasis j)
  rw [hq', hn, mul_one, mul_one] at this
  exact this


/-! ### The 3D Laplacian as a Kronecker sum -/

/-- `P^(3)_{mm'} = Σ_i ∏_j (P^(1) if j = i else M^(1))_{m_j m'_j}`. -/
lemma lap3_entry (n : ℕ) (hn : 2 ≤ n) (m m' : Node 3 n) :
    lapMat 3 n m m' = ∑ i : Fin 3, ∏ j : Fin 3,
      (if j = i then T n (m j) (m' j) else e1 n (m j) (m' j)) := by
  have hn1 : 1 ≤ n := by omega
  let G : Node 3 n → Fin 3 → Fin 3 → ℝ → ℝ := fun m i j t =>
    if j = i then deriv (hat n ((m j : ℕ) + 1)) t else hat n ((m j : ℕ) + 1) t
  have hae : ∀ (m : Node 3 n) (i : Fin 3), wpartialD 3 i (nodal 3 n m) =ᵐ[volume.restrict (openUnitCube 3)]
      fun x => ∏ j, G m i j (x j) := by
    intro m i
    obtain ⟨C, hC⟩ := nodal3_lip n m
    have h := weakDeriv_ae_eq (openUnitCube 3) (isOpen_cube 3) (Pi.single i 1) (nodal 3 n m) _
      (hasWeakDeriv_lip (openUnitCube 3) (nodal 3 n m) hC i)
    refine h.trans (Filter.Eventually.of_forall fun x => ?_)
    exact lineDeriv3 n m x i
  have hall : ∀ᵐ x ∂(volume.restrict (openUnitCube 3)), ∀ i : Fin 3,
      wpartialD 3 i (nodal 3 n m) x = ∏ j, G m i j (x j) ∧
      wpartialD 3 i (nodal 3 n m') x = ∏ j, G m' i j (x j) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hae m i, hae m' i] with x h1 h2
    exact ⟨h1, h2⟩
  have hF : ∀ i, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) =>
      ∏ j, (G m i j (x j) * G m' i j (x j))) (openUnitCube 3) := by
    intro i
    refine int_prod3 (fun j t => G m i j t * G m' i j t) (fun j => ?_) ((n : ℝ) * n) (fun j t => ?_)
    · simp only [G]
      split_ifs
      · exact (measurable_deriv _).mul (measurable_deriv _)
      · exact (by unfold hat; fun_prop : Continuous fun t =>
          hat n ((m j : ℕ) + 1) t * hat n ((m' j : ℕ) + 1) t).measurable
    · simp only [G]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (by simpa using hat_deriv_bound n _ t) (by simpa using hat_deriv_bound n _ t)
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        have := hat_abs_le n ((m j : ℕ) + 1) t
        have := hat_abs_le n ((m' j : ℕ) + 1) t
        nlinarith [abs_nonneg (hat n ((m j : ℕ) + 1) t), abs_nonneg (hat n ((m' j : ℕ) + 1) t)]
  unfold lapMat
  rw [integral_congr_ae (g := fun x => ∑ i : Fin 3, ∏ j, (G m i j (x j) * G m' i j (x j))) ?_]
  · rw [integral_finsetSum _ fun i _ => hF i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transfer3 (fun j t => G m i j t * G m' i j t)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [G]
    by_cases hj : j = i
    · simp only [hj, if_true]
      rw [int01 n hn _ _ (by have := (m i).isLt; omega) (by have := (m' i).isLt; omega)]
      unfold T
      set a := m i
      set b := m' i
      by_cases h1 : a = b
      · rw [if_pos h1, h1]
        have e1' : ¬ ((b : ℕ) + 1 = b) := by omega
        have e2' : ¬ ((b : ℕ) = b + 1) := by omega
        simp only [if_true, eq_false e1', eq_false e2', if_false]
        ring
      · rw [if_neg h1]
        have h1' : (a : ℕ) ≠ (b : ℕ) := fun h => h1 (Fin.ext h)
        by_cases h2 : (b : ℕ) + 1 = a
        · have h3 : (b : ℕ) ≠ (a : ℕ) + 1 := by omega
          rw [if_pos (Or.inl h2.symm)]
          simp only [eq_false h1', eq_true h2, eq_false h3, if_true, if_false]
          ring
        · by_cases h3 : (b : ℕ) = (a : ℕ) + 1
          · rw [if_pos (Or.inr h3)]
            simp only [eq_false h1', eq_false h2, eq_true h3, if_true, if_false]
            ring
          · have h4 : ¬ ((a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1) := by omega
            rw [if_neg h4]
            simp only [eq_false h1', eq_false h2, eq_false h3, if_false]
            ring
    · simp only [hj, if_false]
      exact hat_int n _ _ (by have := (m j).isLt; omega) (by have := (m' j).isLt; omega)
  · filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hx i).1, (hx i).2, ← Finset.prod_mul_distrib]

/-! ### The 1D mass matrix in terms of `T` -/

/-- `M^(1)` as a matrix on `Fin (n-1)`. -/
noncomputable def M1 (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun a b => e1 n a b

lemma M1_eq (n : ℕ) (hn : 1 ≤ n) :
    M1 n = (1 / (6 * n : ℝ)) • ((6 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) -
      (1 / (n : ℝ)) • T n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  ext a b
  simp only [M1, e1, T, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : a = b
  · subst h1; simp; field_simp; ring
  · have h1' : (a : ℕ) ≠ (b : ℕ) := fun h => h1 (Fin.ext h)
    by_cases h2 : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
    · have h2' : (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1 := by omega
      simp only [h1, h1', h2, h2', if_false, if_true]
      field_simp; ring
    · have h2' : ¬ ((a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1) := by omega
      simp only [h1, h1', h2, h2', if_false]
      ring

lemma qf_smul_sub (n : ℕ) (v : Fin (n - 1) → ℝ) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (c d : ℝ) :
    ∑ a, v a * ∑ b, (c • ((d : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) - A)) a b * v b =
      c * (d * ∑ a, v a ^ 2 - ∑ a, v a * ∑ b, A a b * v b) := by
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, mul_sub,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma M1_quad (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    1 / (3 * n : ℝ) * ∑ a, v a ^ 2 ≤ ∑ a, v a * ∑ b, M1 n a b * v b ∧
      ∑ a, v a * ∑ b, M1 n a b * v b ≤ 1 / (n : ℝ) * ∑ a, v a ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : ∑ a, v a * ∑ b, M1 n a b * v b =
      1 / (6 * n : ℝ) * (6 * ∑ a, v a ^ 2 - ∑ a, v a * ∑ b, ((1 / (n : ℝ)) • T n) a b * v b) := by
    rw [M1_eq n (by omega), qf_smul_sub]
  have e2 : ∑ a, v a * ∑ b, ((1 / (n : ℝ)) • T n) a b * v b =
      1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, e2]
  have hl := quad_lower n hn v
  have hu := quad_upper n hn v
  have hs : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  constructor
  · rw [show 1 / (6 * n : ℝ) = 1 / 6 * (1 / n) by field_simp]
    have : 1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b ≤ 4 * ∑ a, v a ^ 2 := by
      calc 1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b ≤ 1 / (n : ℝ) * (4 * n * ∑ a, v a ^ 2) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = 4 * ∑ a, v a ^ 2 := by field_simp
    have h3 : 1 / (3 * n : ℝ) = 1 / 6 * (1 / n) * 2 := by field_simp; ring
    rw [h3]
    have : 0 ≤ 1 / 6 * (1 / (n : ℝ)) := by positivity
    nlinarith
  · have hQ : 0 ≤ ∑ a, v a * ∑ b, T n a b * v b :=
      le_trans (mul_nonneg (by positivity) hs) hl
    have : 0 ≤ 1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b := mul_nonneg (by positivity) hQ
    have h3 : 1 / (6 * n : ℝ) * 6 = 1 / n := by field_simp
    have : 0 ≤ 1 / (6 * n : ℝ) := by positivity
    nlinarith

lemma herm_of_symm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (h : ∀ a b, A a b = A b a) :
    A.IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, h]

lemma T_entry_symm (n : ℕ) (a b : Fin (n - 1)) : T n a b = T n b a := by
  have := (T_symm n).apply a b
  simpa using this.symm

lemma M1_entry_symm (n : ℕ) (a b : Fin (n - 1)) : M1 n a b = M1 n b a := by
  simp only [M1, e1]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The quadratic form of a matrix. -/
def qf {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := ∑ m, v m * ∑ m', T m m' * v m'

lemma qf_eq_dot {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf T v = star v ⬝ᵥ (T *ᵥ v) := by
  simp [qf, dotProduct, Matrix.mulVec]

lemma qf_nonneg {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (hT : T.PosSemidef) (v : ι → ℝ) :
    0 ≤ qf T v := by
  rw [qf_eq_dot]; exact hT.dotProduct_mulVec_nonneg v

lemma qf_add {ι : Type*} [Fintype ι] (T U : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (T + U) v = qf T v + qf U v := by
  simp only [qf, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma qf_sub {ι : Type*} [Fintype ι] (T U : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (T - U) v = qf T v - qf U v := by
  simp only [qf, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma qf_smul {ι : Type*} [Fintype ι] (c : ℝ) (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (c • T) v = c * qf T v := by
  simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring

lemma qf_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    qf (1 : Matrix ι ι ℝ) v = ∑ m, v m ^ 2 := by
  simp only [qf, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun m _ => by ring

lemma qf_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (T : κ → Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (∑ k, T k) v = ∑ k, qf (T k) v := by
  unfold qf
  simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ m, ∑ m', ∑ k, v m * (T k m m' * v m') = ∑ m, ∑ k, ∑ m', v m * (T k m m' * v m') :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ k, ∑ m, ∑ m', v m * (T k m m' * v m') := Finset.sum_comm

lemma psd_of_qf {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : ∀ a b, A a b = A b a)
    (hq : ∀ v, 0 ≤ qf A v) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_symm A hA) fun v => by
    rw [← qf_eq_dot]; exact hq v

/-! ### PSD bounds for `T` and `M1` -/

lemma T_lo (n : ℕ) (hn : 2 ≤ n) : (T n - (1 / (n : ℝ)) • 1).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, T_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := quad_lower n hn v
    simp only [qf]; linarith

lemma T_hi (n : ℕ) (hn : 2 ≤ n) : ((4 * (n : ℝ)) • 1 - T n).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, T_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := quad_upper n hn v
    simp only [qf]; linarith

lemma T_psd (n : ℕ) (hn : 2 ≤ n) : (T n).PosSemidef := by
  have h := (T_lo n hn).add ((Matrix.PosSemidef.one).smul (by positivity : (0 : ℝ) ≤ 1 / n))
  simpa using h

lemma M1_lo (n : ℕ) (hn : 2 ≤ n) : (M1 n - (1 / (3 * n : ℝ)) • 1).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, M1_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := (M1_quad n hn v).1
    simp only [qf]; linarith

lemma M1_hi (n : ℕ) (hn : 2 ≤ n) : ((1 / (n : ℝ)) • 1 - M1 n).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, M1_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := (M1_quad n hn v).2
    simp only [qf]; linarith

lemma M1_psd (n : ℕ) (hn : 2 ≤ n) : (M1 n).PosSemidef := by
  have h := (M1_lo n hn).add ((Matrix.PosSemidef.one).smul (by positivity : (0 : ℝ) ≤ 1 / (3 * n)))
  simpa using h

/-! ### Hadamard products of pullbacks -/

lemma had3_lower {ι : Type*} [Fintype ι] (X0 X1 X2 D0 D1 D2 : Matrix ι ι ℝ) (c0 c1 c2 : ℝ)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hX1 : X1.PosSemidef) (hX2 : X2.PosSemidef)
    (hD0 : D0.PosSemidef) (hD1 : D1.PosSemidef) (hE0 : (X0 - c0 • D0).PosSemidef)
    (hE1 : (X1 - c1 • D1).PosSemidef) (hE2 : (X2 - c2 • D2).PosSemidef) (v : ι → ℝ) :
    c0 * c1 * c2 * qf (D0 ⊙ D1 ⊙ D2) v ≤ qf (X0 ⊙ X1 ⊙ X2) v := by
  have hsplit : X0 ⊙ X1 ⊙ X2 = (X0 - c0 • D0) ⊙ X1 ⊙ X2 + (c0 • D0) ⊙ (X1 - c1 • D1) ⊙ X2 +
      (c0 • D0) ⊙ (c1 • D1) ⊙ (X2 - c2 • D2) + (c0 * c1 * c2) • (D0 ⊙ D1 ⊙ D2) := by
    ext a b
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have h1 := qf_nonneg _ ((hE0.hadamard hX1).hadamard hX2) v
  have h2 := qf_nonneg _ (((hD0.smul hc0).hadamard hE1).hadamard hX2) v
  have h3 := qf_nonneg _ (((hD0.smul hc0).hadamard (hD1.smul hc1)).hadamard hE2) v
  rw [hsplit, qf_add, qf_add, qf_add, qf_smul]
  linarith

lemma had3_upper {ι : Type*} [Fintype ι] (X0 X1 X2 D0 D1 D2 : Matrix ι ι ℝ) (C0 C1 C2 : ℝ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hX0 : X0.PosSemidef) (hX1 : X1.PosSemidef)
    (hD1 : D1.PosSemidef) (hD2 : D2.PosSemidef) (hF0 : (C0 • D0 - X0).PosSemidef)
    (hF1 : (C1 • D1 - X1).PosSemidef) (hF2 : (C2 • D2 - X2).PosSemidef) (v : ι → ℝ) :
    qf (X0 ⊙ X1 ⊙ X2) v ≤ C0 * C1 * C2 * qf (D0 ⊙ D1 ⊙ D2) v := by
  have hsplit : (C0 * C1 * C2) • (D0 ⊙ D1 ⊙ D2) = X0 ⊙ X1 ⊙ X2 +
      (C0 • D0 - X0) ⊙ (C1 • D1) ⊙ (C2 • D2) + X0 ⊙ (C1 • D1 - X1) ⊙ (C2 • D2) +
      X0 ⊙ X1 ⊙ (C2 • D2 - X2) := by
    ext a b
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have h1 := qf_nonneg _ ((hF0.hadamard (hD1.smul hC1)).hadamard (hD2.smul hC2)) v
  have h2 := qf_nonneg _ ((hX0.hadamard hF1).hadamard (hD2.smul hC2)) v
  have h3 := qf_nonneg _ ((hX0.hadamard hX1).hadamard hF2) v
  have := congrArg (fun M => qf M v) hsplit
  simp only [qf_add, qf_smul] at this
  linarith

/-- Pullback of a matrix on `Fin (n-1)` along the coordinate `j`. -/
def pb {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    Matrix (Node 3 n) (Node 3 n) ℝ :=
  A.submatrix (fun m => m j) (fun m => m j)

lemma pb_psd {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (hA : A.PosSemidef) :
    (pb j A).PosSemidef := hA.submatrix _

lemma pb_sub_smul {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (c : ℝ) :
    pb j A - c • pb j 1 = pb j (A - c • 1) := by
  ext m m'; simp [pb]

lemma pb_smul_sub {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (c : ℝ) :
    c • pb j 1 - pb j A = pb j (c • 1 - A) := by
  ext m m'; simp [pb]

lemma pb_one_had {n : ℕ} :
    (pb 0 (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) ⊙ pb 1 1 ⊙ pb 2 1 =
      (1 : Matrix (Node 3 n) (Node 3 n) ℝ) := by
  ext m m'
  simp only [pb, Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : m = m'
  · subst h; simp
  · have : ∃ j, m j ≠ m' j := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    obtain ⟨j, hj⟩ := this
    rw [if_neg h]
    fin_cases j <;> simp_all


/-! ### `P^(3)` as a sum of Hadamard products -/

/-- The 1D factor of the `i`-th Kronecker term in direction `j`. -/
noncomputable def Afac (n : ℕ) (i j : Fin 3) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  if j = i then T n else M1 n

noncomputable def Kterm (n : ℕ) (i : Fin 3) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  pb 0 (Afac n i 0) ⊙ pb 1 (Afac n i 1) ⊙ pb 2 (Afac n i 2)

lemma lap3_eq (n : ℕ) (hn : 2 ≤ n) : lapMat 3 n = ∑ i, Kterm n i := by
  ext m m'
  rw [lap3_entry n hn, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Kterm, pb, Matrix.hadamard_apply, Matrix.submatrix_apply, Fin.prod_univ_three, Afac]
  split_ifs <;> rfl


lemma Afac_psd (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) : (Afac n i j).PosSemidef := by
  unfold Afac; split_ifs
  · exact T_psd n hn
  · exact M1_psd n hn

lemma Afac_lo (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) :
    (Afac n i j - (if j = i then 1 / (n : ℝ) else 1 / (3 * n : ℝ)) • 1).PosSemidef := by
  unfold Afac; split_ifs
  · exact T_lo n hn
  · exact M1_lo n hn

lemma Afac_hi (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) :
    ((if j = i then 4 * (n : ℝ) else 1 / (n : ℝ)) • 1 - Afac n i j).PosSemidef := by
  unfold Afac; split_ifs
  · exact T_hi n hn
  · exact M1_hi n hn

lemma Kterm_bounds (n : ℕ) (hn : 2 ≤ n) (i : Fin 3) (v : Node 3 n → ℝ) :
    1 / (9 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2 ≤ qf (Kterm n i) v ∧
      qf (Kterm n i) v ≤ 4 / (n : ℝ) * ∑ m, v m ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : Fin 3 → ℝ := fun j => if j = i then 1 / (n : ℝ) else 1 / (3 * n : ℝ)
  let C : Fin 3 → ℝ := fun j => if j = i then 4 * (n : ℝ) else 1 / (n : ℝ)
  have hc : ∀ j, 0 ≤ c j := fun j => by simp only [c]; split_ifs <;> positivity
  have hC : ∀ j, 0 ≤ C j := fun j => by simp only [C]; split_ifs <;> positivity
  have hD : ∀ j : Fin 3, (pb j (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).PosSemidef :=
    fun j => pb_psd j 1 Matrix.PosSemidef.one
  have hlo := had3_lower (pb 0 (Afac n i 0)) (pb 1 (Afac n i 1)) (pb 2 (Afac n i 2))
    (pb 0 1) (pb 1 1) (pb 2 1) (c 0) (c 1) (c 2) (hc 0) (hc 1)
    (pb_psd 1 _ (Afac_psd n hn i 1)) (pb_psd 2 _ (Afac_psd n hn i 2)) (hD 0) (hD 1)
    (by rw [pb_sub_smul]; exact pb_psd 0 _ (Afac_lo n hn i 0))
    (by rw [pb_sub_smul]; exact pb_psd 1 _ (Afac_lo n hn i 1))
    (by rw [pb_sub_smul]; exact pb_psd 2 _ (Afac_lo n hn i 2)) v
  have hhi := had3_upper (pb 0 (Afac n i 0)) (pb 1 (Afac n i 1)) (pb 2 (Afac n i 2))
    (pb 0 1) (pb 1 1) (pb 2 1) (C 0) (C 1) (C 2) (hC 1) (hC 2)
    (pb_psd 0 _ (Afac_psd n hn i 0)) (pb_psd 1 _ (Afac_psd n hn i 1)) (hD 1) (hD 2)
    (by rw [pb_smul_sub]; exact pb_psd 0 _ (Afac_hi n hn i 0))
    (by rw [pb_smul_sub]; exact pb_psd 1 _ (Afac_hi n hn i 1))
    (by rw [pb_smul_sub]; exact pb_psd 2 _ (Afac_hi n hn i 2)) v
  rw [pb_one_had, qf_one] at hlo hhi
  have hc3 : c 0 * c 1 * c 2 = 1 / (9 * (n : ℝ) ^ 3) := by
    simp only [c]; fin_cases i <;> simp <;> field_simp <;> ring
  have hC3 : C 0 * C 1 * C 2 = 4 / (n : ℝ) := by
    simp only [C]; fin_cases i <;> simp <;> field_simp <;> ring
  rw [hc3] at hlo
  rw [hC3] at hhi
  exact ⟨hlo, hhi⟩

lemma lap3_quad (n : ℕ) (hn : 2 ≤ n) (v : Node 3 n → ℝ) :
    1 / (3 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2 ≤ ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' ∧
      ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' ≤ 12 / (n : ℝ) * ∑ m, v m ^ 2 := by
  have hq : ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' = ∑ i, qf (Kterm n i) v := by
    rw [← qf_sum, ← lap3_eq n hn]; rfl
  rw [hq]
  have h0 := Kterm_bounds n hn 0 v
  have h1 := Kterm_bounds n hn 1 v
  have h2 := Kterm_bounds n hn 2 v
  rw [Fin.sum_univ_three]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · have : 1 / (3 * (n : ℝ) ^ 3) = 3 * (1 / (9 * (n : ℝ) ^ 3)) := by field_simp; ring
    rw [this]; linarith
  · have : 12 / (n : ℝ) = 3 * (4 / (n : ℝ)) := by ring
    rw [this]; linarith

/-! ### Tensor eigenvectors -/

lemma M1_eig (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    M1 n *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      (1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ)))) •
        (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  rw [M1_eq n hn, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, T_eig n θ hθ, smul_smul, ← sub_smul, smul_smul]

lemma Afac_eig (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) (i j : Fin 3) :
    Afac n i j *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      (if j = i then (n : ℝ) * (2 - 2 * Real.cos θ)
        else 1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ)))) •
        (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  unfold Afac; split_ifs
  · exact T_eig n θ hθ
  · exact M1_eig n hn θ hθ

lemma lap3_eig_gen (n : ℕ) (hn : 2 ≤ n) (u : Fin (n - 1) → ℝ) (lam mu : ℝ)
    (heig : ∀ i j, Afac n i j *ᵥ u = (if j = i then lam else mu) • u) :
    lapMat 3 n *ᵥ (fun m : Node 3 n => ∏ j, u (m j)) =
      (3 * lam * mu ^ 2) • (fun m : Node 3 n => ∏ j, u (m j)) := by
  funext m
  rw [lap3_eq n hn, Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hK : ∀ i, (Kterm n i *ᵥ fun m : Node 3 n => ∏ j, u (m j)) m =
      ∏ j, ((if j = i then lam else mu) * u (m j)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Kterm, pb, Matrix.hadamard_apply, Matrix.submatrix_apply]
    have e : ∀ m' : Node 3 n, Afac n i 0 (m 0) (m' 0) * Afac n i 1 (m 1) (m' 1) *
        Afac n i 2 (m 2) (m' 2) * ∏ j, u (m' j) = ∏ j, (Afac n i j (m j) (m' j) * u (m' j)) := by
      intro m'; simp only [Fin.prod_univ_three]; ring
    simp only [e]
    rw [← Fintype.prod_sum (fun j b => Afac n i j (m j) b * u b)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := congrFun (heig i j) (m j)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this
  simp only [hK]
  simp only [Finset.prod_mul_distrib, Fin.sum_univ_three, Fin.prod_univ_three]
  simp
  ring

lemma lap3_eig (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    lapMat 3 n *ᵥ (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) * θ)) =
      (3 * ((n : ℝ) * (2 - 2 * Real.cos θ)) *
        (1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ)))) ^ 2) •
        (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) * θ)) :=
  lap3_eig_gen n hn (fun b => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) _ _
    (fun i j => Afac_eig n (by omega) θ hθ i j)


lemma lap3_symm (n : ℕ) (hn : 2 ≤ n) : (lapMat 3 n).IsHermitian := by
  refine herm_of_symm _ fun m m' => ?_
  rw [lap3_entry n hn, lap3_entry n hn]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact T_entry_symm n _ _
  · exact M1_entry_symm n _ _

lemma lap3_spec (n : ℕ) (hn : 2 ≤ n) :
    1 / 3 * (1 / (n : ℝ)) ^ 3 ≤ eigMin (lapMat 3 n) ∧
      eigMin (lapMat 3 n) ≤ 3 * Real.pi ^ 2 * (1 / (n : ℝ)) ^ 3 ∧
      2 / 3 * (1 / (n : ℝ)) ≤ eigMax (lapMat 3 n) ∧ eigMax (lapMat 3 n) ≤ 12 * (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hin := spec_in (lapMat 3 n) (lap3_symm n hn) (1 / (3 * (n : ℝ) ^ 3)) (12 / (n : ℝ))
    (lap3_quad n hn)
  have hbb : BddBelow (spectrum ℝ (lapMat 3 n)) := ⟨_, fun x hx => (hin x hx).1⟩
  have hba : BddAbove (spectrum ℝ (lapMat 3 n)) := ⟨_, fun x hx => (hin x hx).2⟩
  have hpi_n : 0 < Real.pi / n := div_pos Real.pi_pos hnpos
  have hpi_n' : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hsin : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hpi_n hpi_n'
  have hθ1 : Real.sin (n * (Real.pi / n)) = 0 := by
    rw [mul_div_cancel₀ _ hnpos.ne']; exact Real.sin_pi
  have hθ2 : Real.sin (n * ((n - 1 : ℝ) * Real.pi / n)) = 0 := by
    rw [show (n : ℝ) * ((n - 1 : ℝ) * Real.pi / n) = ((n - 1 : ℕ) : ℝ) * Real.pi by
      push_cast [show 1 ≤ n by omega]; field_simp]
    exact Real.sin_nat_mul_pi _
  let m0 : Node 3 n := fun _ => ⟨0, by omega⟩
  have hw1 : (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) * (Real.pi / n))) ≠ 0 := by
    intro h
    have := congrFun h m0
    simp only [Pi.zero_apply, m0, zero_add, Nat.cast_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at this
    exact absurd this (pow_pos hsin 3).ne'
  have hw2 : (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) *
      ((n - 1 : ℝ) * Real.pi / n))) ≠ 0 := by
    intro h
    have := congrFun h m0
    simp only [Pi.zero_apply, m0, zero_add, Nat.cast_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at this
    rw [show (n - 1 : ℝ) * Real.pi / n = Real.pi - Real.pi / n by field_simp, Real.sin_pi_sub] at this
    exact absurd this (pow_pos hsin 3).ne'
  have hm1 := mem_spectrum_of_eig _ _ hw1 _ (lap3_eig n hn (Real.pi / n) hθ1)
  have hm2 := mem_spectrum_of_eig _ _ hw2 _ (lap3_eig n hn ((n - 1 : ℝ) * Real.pi / n) hθ2)
  have hne : (spectrum ℝ (lapMat 3 n)).Nonempty := ⟨_, hm1⟩
  have hmu : ∀ θ : ℝ, 1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ))) =
      (4 + 2 * Real.cos θ) / (6 * n) := by
    intro θ; field_simp; ring
  have hc1 := Real.cos_le_one (Real.pi / n)
  have hc2 := Real.neg_one_le_cos (Real.pi / n)
  have hcos0 : 0 ≤ Real.cos (Real.pi / n) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := le_csInf hne fun x hx => (hin x hx).1
    calc 1 / 3 * (1 / (n : ℝ)) ^ 3 = 1 / (3 * (n : ℝ) ^ 3) := by field_simp
      _ ≤ _ := this
  · refine (csInf_le hbb hm1).trans ?_
    rw [hmu]
    have hlam0 : 0 ≤ (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) := by nlinarith
    have hlam1 : (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) ≤ Real.pi ^ 2 * (1 / (n : ℝ)) := by
      have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)
      calc (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) ≤ (n : ℝ) * ((Real.pi / n) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hnpos.le
        _ = Real.pi ^ 2 * (1 / (n : ℝ)) := by field_simp
    have hmu0 : 0 ≤ (4 + 2 * Real.cos (Real.pi / n)) / (6 * n) := by
      apply div_nonneg (by linarith) (by positivity)
    have hmu1 : (4 + 2 * Real.cos (Real.pi / n)) / (6 * n) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnpos]; nlinarith
    calc 3 * ((n : ℝ) * (2 - 2 * Real.cos (Real.pi / n))) *
          ((4 + 2 * Real.cos (Real.pi / n)) / (6 * n)) ^ 2
        ≤ 3 * (Real.pi ^ 2 * (1 / (n : ℝ))) * (1 / (n : ℝ)) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlam1 (by norm_num))
            (pow_le_pow_left₀ hmu0 hmu1 2) (sq_nonneg _) (by positivity)
      _ = 3 * Real.pi ^ 2 * (1 / (n : ℝ)) ^ 3 := by ring
  · refine le_trans ?_ (le_csSup hba hm2)
    rw [hmu, show (n - 1 : ℝ) * Real.pi / n = Real.pi - Real.pi / n by field_simp, Real.cos_pi_sub]
    have hlam : 2 * (n : ℝ) ≤ (n : ℝ) * (2 - 2 * -Real.cos (Real.pi / n)) := by nlinarith
    have hmu : 1 / (3 * n : ℝ) ≤ (4 + 2 * -Real.cos (Real.pi / n)) / (6 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc 2 / 3 * (1 / (n : ℝ)) = 3 * (2 * (n : ℝ)) * (1 / (3 * n : ℝ)) ^ 2 := by
          field_simp
      _ ≤ 3 * ((n : ℝ) * (2 - 2 * -Real.cos (Real.pi / n))) *
          ((4 + 2 * -Real.cos (Real.pi / n)) / (6 * n)) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlam (by norm_num))
            (pow_le_pow_left₀ (by positivity) hmu 2) (sq_nonneg _) (by nlinarith)
  · have := csSup_le hne fun x hx => (hin x hx).2
    calc eigMax (lapMat 3 n) ≤ 12 / (n : ℝ) := this
      _ = 12 * (1 / (n : ℝ)) := by ring

lemma coord_measurable (i : Fin 3) : Measurable (fun x : E3 => x i) :=
  (by fun_prop : Continuous (fun x : E3 => x i)).measurable

lemma measurableSet_box (I : Fin 3 → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {x : E3 | ∀ i, x i ∈ I i} := by
  have : {x : E3 | ∀ i, x i ∈ I i} = ⋂ i, (fun x : E3 => x i) ⁻¹' (I i) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i => coord_measurable i (hI i)

lemma measurableSet_Omega : MeasurableSet Omega := by
  have : Omega = {x : E3 | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [Omega, openUnitCube]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma Omega_sub : Omega ⊆ closedCube := by
  intro x hx i
  exact ⟨(hx i).1.le, (hx i).2.le⟩

lemma volume_Omega : volume Omega ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : Omega = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [Omega, openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma region_meas (data : NeutronData) (r : Fin data.z) : MeasurableSet (data.region r) := by
  obtain ⟨I, hI, hreg⟩ := data.region_cuboid r
  rw [hreg]
  exact measurableSet_box I fun i => (hI i).1.measurableSet

/-- A function constant on each material region is a.e.-strongly measurable on `Ω`. -/
lemma aesm_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    AEStronglyMeasurable f (volume.restrict Omega) := by
  classical
  let cval : Fin data.z → ℝ := fun r => if h : (data.region r).Nonempty then f h.some else 0
  let g : E3 → ℝ := fun x => ∑ r, (data.region r).indicator (fun _ => cval r) x
  have hg : Measurable g := Finset.measurable_sum _ fun r _ =>
    (measurable_const.indicator (region_meas data r))
  have heq : ∀ x ∈ Omega, g x = f x := by
    intro x hx
    have hxc : x ∈ closedCube := Omega_sub hx
    rw [← data.region_cover] at hxc
    obtain ⟨r0, hr0⟩ := Set.mem_iUnion.mp hxc
    simp only [g]
    rw [Finset.sum_eq_single r0]
    · rw [Set.indicator_of_mem hr0]
      simp only [cval]
      rw [dif_pos ⟨x, hr0⟩]
      exact hf r0 _ (Set.Nonempty.some_mem _) x hr0
    · intro r _ hr
      apply Set.indicator_of_notMem
      intro hxr
      exact Set.disjoint_left.mp (data.region_disjoint hr) hxr hr0
    · simp
  exact (hg.aestronglyMeasurable).congr (ae_restrict_of_forall_mem measurableSet_Omega heq)

theorem spec_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    lo ≤ eigMin M ∧ eigMin M ≤ hi ∧ lo ≤ eigMax M ∧ eigMax M ≤ hi := by
  have hb : ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
    intro x hx
    rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    have hw := hherm.mulVec_eigenvectorBasis j
    have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
      have := (hherm.eigenvectorBasis).orthonormal.1 j
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa using this
    have hq' : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
        hherm.eigenvalues j := by
      have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
          hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
      simp only [this]
      have : ∑ s, hherm.eigenvectorBasis j s *
          (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
          hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hn, mul_one]
    have := hq (hherm.eigenvectorBasis j)
    rw [hq', hn, mul_one, mul_one] at this
    exact this
  obtain ⟨x0, hx0⟩ : (spectrum ℝ M).Nonempty := by
    rw [hherm.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  have hlo : BddBelow (spectrum ℝ M) := ⟨lo, fun x hx => (hb x hx).1⟩
  have hhi : BddAbove (spectrum ℝ M) := ⟨hi, fun x hx => (hb x hx).2⟩
  exact ⟨le_csInf ⟨x0, hx0⟩ fun x hx => (hb x hx).1, (csInf_le hlo hx0).trans (hb x0 hx0).2,
    (hb x0 hx0).1.trans (le_csSup hhi hx0), csSup_le ⟨x0, hx0⟩ fun x hx => (hb x hx).2⟩


/-! ### The diffusion coefficient -/

lemma D_image_finite (data : NeutronData) : (data.D '' closedCube).Finite := by
  have : data.D '' closedCube ⊆ ⋃ r, data.D '' data.region r := by
    rw [← data.region_cover, Set.image_iUnion]
  refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact data.D_const r x hx y hy

lemma closedCube_nonempty : closedCube.Nonempty := ⟨0, fun i => by simp⟩

lemma Dmin_pos (data : NeutronData) : 0 < data.Dmin := by
  have hmem := (closedCube_nonempty.image data.D).csInf_mem (D_image_finite data)
  obtain ⟨x, hx, hxe⟩ := hmem
  unfold NeutronData.Dmin
  rw [← hxe]
  exact data.D_pos x hx

lemma Dmin_le (data : NeutronData) (x : E3) (hx : x ∈ closedCube) : data.Dmin ≤ data.D x :=
  csInf_le (D_image_finite data).bddBelow ⟨x, hx, rfl⟩

lemma le_Dmax (data : NeutronData) (x : E3) (hx : x ∈ closedCube) : data.D x ≤ data.Dmax :=
  le_csSup (D_image_finite data).bddAbove ⟨x, hx, rfl⟩

lemma Dmax_pos (data : NeutronData) : 0 < data.Dmax := by
  have h0 : (0 : E3) ∈ closedCube := fun i => by simp
  exact (data.D_pos _ h0).trans_le (le_Dmax data _ h0)

/-! ### Gradients of the nodal functions -/

noncomputable def Gf (n : ℕ) (m : Node 3 n) (i j : Fin 3) (t : ℝ) : ℝ :=
  if j = i then deriv (hat n ((m j : ℕ) + 1)) t else hat n ((m j : ℕ) + 1) t

noncomputable def gfun (n : ℕ) (m : Node 3 n) (i : Fin 3) (x : E3) : ℝ := ∏ j, Gf n m i j (x j)

lemma Gf_meas (n : ℕ) (m : Node 3 n) (i j : Fin 3) : Measurable (Gf n m i j) := by
  unfold Gf
  split_ifs
  · exact measurable_deriv _
  · exact (by unfold hat; fun_prop : Continuous fun t => hat n ((m j : ℕ) + 1) t).measurable

lemma gfun_meas (n : ℕ) (m : Node 3 n) (i : Fin 3) : Measurable (gfun n m i) :=
  Finset.measurable_prod _ fun j _ => (Gf_meas n m i j).comp
    (by fun_prop : Continuous (fun x : E3 => x j)).measurable

lemma Gf_bound (n : ℕ) (hn : 1 ≤ n) (m : Node 3 n) (i j : Fin 3) (t : ℝ) : |Gf n m i j t| ≤ n := by
  unfold Gf
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  split_ifs
  · simpa using hat_deriv_bound n ((m j : ℕ) + 1) t
  · exact (hat_abs_le n _ t).trans hn'

lemma gfun_bound (n : ℕ) (hn : 1 ≤ n) (m : Node 3 n) (i : Fin 3) (x : E3) :
    |gfun n m i x| ≤ (n : ℝ) ^ 3 := by
  unfold gfun
  rw [Finset.abs_prod]
  calc ∏ j, |Gf n m i j (x j)| ≤ ∏ _j : Fin 3, (n : ℝ) :=
        Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => Gf_bound n hn m i j _)
    _ = (n : ℝ) ^ 3 := by simp

lemma wpartial_ae3 (n : ℕ) (m : Node 3 n) (i : Fin 3) :
    wpartial i (nodal 3 n m) =ᵐ[volume.restrict Omega] gfun n m i := by
  obtain ⟨C, hC⟩ := nodal3_lip n m
  have h := weakDeriv_ae_eq (openUnitCube 3) (isOpen_cube 3) (Pi.single i 1) (nodal 3 n m) _
    (hasWeakDeriv_lip (openUnitCube 3) (nodal 3 n m) hC i)
  refine h.trans (Filter.Eventually.of_forall fun x => ?_)
  exact lineDeriv3 n m x i

lemma grad_ae (n : ℕ) (m m' : Node 3 n) :
    ∀ᵐ x ∂(volume.restrict Omega), ∀ i : Fin 3,
      wpartial i (nodal 3 n m) x = gfun n m i x ∧ wpartial i (nodal 3 n m') x = gfun n m' i x := by
  rw [ae_all_iff]
  intro i
  filter_upwards [wpartial_ae3 n m i, wpartial_ae3 n m' i] with x h1 h2
  exact ⟨h1, h2⟩

lemma stiff_entry (data : NeutronData) (n : ℕ) (m m' : Node 3 n) :
    stiffMat data n m m' = ∫ x in Omega, data.D x * ∑ i, gfun n m i x * gfun n m' i x := by
  unfold stiffMat gradDot
  refine integral_congr_ae ?_
  filter_upwards [grad_ae n m m'] with x hx
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hx i).1, (hx i).2]

lemma lap_entry3 (n : ℕ) (m m' : Node 3 n) :
    lapMat 3 n m m' = ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * ∑ i, gfun n m i x * gfun n m' i x := by
  unfold lapMat
  refine integral_congr_ae ?_
  filter_upwards [grad_ae n m m'] with x hx
  simp only [one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (hx i).1 (hx i).2

lemma int_wgg (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega)) (K : ℝ)
    (hK : ∀ x ∈ Omega, |wt x| ≤ K) (n : ℕ) (hn : 1 ≤ n) (m m' : Node 3 n) (i : Fin 3) :
    IntegrableOn (fun x => wt x * (gfun n m i x * gfun n m' i x)) Omega := by
  have hmeas : AEStronglyMeasurable (fun x => wt x * (gfun n m i x * gfun n m' i x))
      (volume.restrict Omega) :=
    hwt.mul ((gfun_meas n m i).mul (gfun_meas n m' i)).aestronglyMeasurable
  have h : IntegrableOn (fun x => wt x * (gfun n m i x * gfun n m' i x)) Set.univ
      (volume.restrict Omega) := by
    refine Measure.integrableOn_of_bounded (M := K * ((n : ℝ) ^ 3 * (n : ℝ) ^ 3)) ?_ hmeas ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact volume_Omega
    · rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hK x hx) (mul_le_mul (gfun_bound n hn m i x) (gfun_bound n hn m' i x)
        (abs_nonneg _) (by positivity)) (by positivity)
        ((abs_nonneg _).trans (hK x hx))
  simpa [IntegrableOn, Measure.restrict_univ] using h

lemma grad_expand (n : ℕ) (wt : E3 → ℝ) (v : Node 3 n → ℝ) (x : E3) :
    wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 =
      ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
  calc wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2
      = ∑ i, ∑ m, ∑ m', v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        ring
    _ = ∑ m, ∑ i, ∑ m', v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := Finset.sum_comm
    _ = ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm

lemma quad_grad (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega)) (K : ℝ)
    (hK : ∀ x ∈ Omega, |wt x| ≤ K) (n : ℕ) (hn : 1 ≤ n) (v : Node 3 n → ℝ) :
    ∑ m, v m * ∑ m', (∫ x in Omega, wt x * ∑ i, gfun n m i x * gfun n m' i x) * v m' =
      ∫ x in Omega, wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
  have hint := int_wgg wt hwt K hK n hn
  calc ∑ m, v m * ∑ m', (∫ x in Omega, wt x * ∑ i, gfun n m i x * gfun n m' i x) * v m'
      = ∑ m, ∑ m', ∑ i, ∫ x in Omega, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have e2 : (∫ x in Omega, wt x * ∑ i, gfun n m i x * gfun n m' i x) =
            ∑ i, ∫ x in Omega, wt x * (gfun n m i x * gfun n m' i x) := by
          simp only [Finset.mul_sum]
          exact integral_finsetSum _ fun i _ => hint m m' i
        rw [e2, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]; ring
    _ = ∫ x in Omega, ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun m' _ => ?_
            rw [integral_finsetSum]
            intro i _
            exact (hint m m' i).const_mul _
          · intro m' _
            exact integrable_finsetSum _ fun i _ => (hint m m' i).const_mul _
        · intro m _
          exact integrable_finsetSum _ fun m' _ => integrable_finsetSum _ fun i _ =>
            (hint m m' i).const_mul _
    _ = ∫ x in Omega, wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
        congr 1; ext x; rw [grad_expand]

lemma int_wS (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega)) (K : ℝ)
    (hK : ∀ x ∈ Omega, |wt x| ≤ K) (n : ℕ) (hn : 1 ≤ n) (v : Node 3 n → ℝ) :
    IntegrableOn (fun x => wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2) Omega := by
  have hint := int_wgg wt hwt K hK n hn
  have e : (fun x => wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2) =
      fun x => ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
    ext x; exact grad_expand n wt v x
  rw [e]
  exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
    integrable_finsetSum _ fun i _ => (hint m m' i).const_mul _

lemma stiff_compare (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (v : Node 3 n → ℝ) :
    data.Dmin * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' ≤
        ∑ m, v m * ∑ m', stiffMat data n m m' * v m' ∧
      ∑ m, v m * ∑ m', stiffMat data n m m' * v m' ≤
        data.Dmax * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' := by
  set dmin := data.Dmin
  set dmax := data.Dmax
  have hdmin : 0 < dmin := Dmin_pos data
  have hdmax : 0 < dmax := Dmax_pos data
  have hD_meas := aesm_of_const data data.D data.D_const
  have hD_bdd : ∀ x ∈ Omega, |data.D x| ≤ dmax := by
    intro x hx
    rw [abs_of_pos (data.D_pos x (Omega_sub hx))]
    exact le_Dmax data x (Omega_sub hx)
  have h1 : AEStronglyMeasurable (fun _ : E3 => (1 : ℝ)) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have h1b : ∀ x ∈ Omega, |(fun _ : E3 => (1 : ℝ)) x| ≤ 1 := by intro x _; simp
  have hcmin : AEStronglyMeasurable (fun _ : E3 => dmin) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have hcmax : AEStronglyMeasurable (fun _ : E3 => dmax) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have hcminb : ∀ x ∈ Omega, |(fun _ : E3 => dmin) x| ≤ dmin := by
    intro x _; simp [abs_of_pos hdmin]
  have hcmaxb : ∀ x ∈ Omega, |(fun _ : E3 => dmax) x| ≤ dmax := by
    intro x _; simp [abs_of_pos hdmax]
  have hP : ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' =
      ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
    rw [← quad_grad _ h1 1 h1b n hn v]
    simp only [lap_entry3]
  have hL : ∑ m, v m * ∑ m', stiffMat data n m m' * v m' =
      ∫ x in Omega, data.D x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
    rw [← quad_grad _ hD_meas dmax hD_bdd n hn v]
    simp only [stiff_entry]
  have hconst : ∀ c : ℝ, ∫ x in Omega, (fun _ : E3 => c) x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 =
      c * ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
    intro c
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hS : ∀ x, 0 ≤ ∑ i, (∑ m, v m * gfun n m i x) ^ 2 :=
    fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · rw [hP, hL, ← hconst dmin]
    exact setIntegral_mono_on (int_wS _ hcmin dmin hcminb n hn v)
      (int_wS _ hD_meas dmax hD_bdd n hn v) measurableSet_Omega
      (fun x hx => mul_le_mul_of_nonneg_right (Dmin_le data x (Omega_sub hx)) (hS x))
  · rw [hP, hL, ← hconst dmax]
    exact setIntegral_mono_on (int_wS _ hD_meas dmax hD_bdd n hn v)
      (int_wS _ hcmax dmax hcmaxb n hn v) measurableSet_Omega
      (fun x hx => mul_le_mul_of_nonneg_right (le_Dmax data x (Omega_sub hx)) (hS x))

lemma stiff_symm (data : NeutronData) (n : ℕ) : (stiffMat data n).IsHermitian := by
  refine herm_of_symm _ fun m m' => ?_
  unfold stiffMat gradDot
  congr 1; ext x
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma stiff_spec (data : NeutronData) (n : ℕ) (hn : 2 ≤ n) :
    data.Dmin / 3 * (1 / (n : ℝ)) ^ 3 ≤ eigMin (stiffMat data n) ∧
      eigMax (stiffMat data n) ≤ 12 * data.Dmax * (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : Nonempty (Node 3 n) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hdmin := Dmin_pos data
  have hdmax := Dmax_pos data
  obtain ⟨h1, -, -, h4⟩ := spec_bounds (stiffMat data n) (stiff_symm data n)
    (data.Dmin / 3 * (1 / (n : ℝ)) ^ 3) (12 * data.Dmax * (1 / (n : ℝ))) fun v => by
      obtain ⟨hl, hu⟩ := lap3_quad n hn v
      obtain ⟨cl, cu⟩ := stiff_compare data n (by omega) v
      constructor
      · calc data.Dmin / 3 * (1 / (n : ℝ)) ^ 3 * ∑ i, v i ^ 2
            = data.Dmin * (1 / (3 * (n : ℝ) ^ 3) * ∑ i, v i ^ 2) := by field_simp
          _ ≤ data.Dmin * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' :=
              mul_le_mul_of_nonneg_left hl hdmin.le
          _ ≤ _ := cl
      · calc ∑ m, v m * ∑ m', stiffMat data n m m' * v m'
            ≤ data.Dmax * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' := cu
          _ ≤ data.Dmax * (12 / (n : ℝ) * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left hu hdmax.le
          _ = 12 * data.Dmax * (1 / (n : ℝ)) * ∑ i, v i ^ 2 := by ring
  exact ⟨h1, h4⟩


end L29E


namespace L29F
open NeutronDiffQ

/-! ### The index-space tent profile -/

noncomputable def sig (K0 W : ℕ) (k : ℕ) : ℝ := max 0 (1 - |(k : ℝ) - ((K0 : ℝ) + 1)| / W)

lemma sig_nonneg (K0 W k : ℕ) : 0 ≤ sig K0 W k := le_max_left _ _

lemma sig_le_one (K0 W k : ℕ) : sig K0 W k ≤ 1 := by
  unfold sig
  apply max_le zero_le_one
  have : 0 ≤ |(k : ℝ) - ((K0 : ℝ) + 1)| / W := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma sig_lip (K0 W k : ℕ) (hW : 1 ≤ W) : |sig K0 W (k + 1) - sig K0 W k| ≤ 1 / W := by
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  unfold sig
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (1 - |((k + 1 : ℕ) : ℝ) - ((K0 : ℝ) + 1)| / W) - (1 - |(k : ℝ) - ((K0 : ℝ) + 1)| / W) =
      (|(k : ℝ) - ((K0 : ℝ) + 1)| - |((k + 1 : ℕ) : ℝ) - ((K0 : ℝ) + 1)|) / W by ring]
  rw [abs_div, abs_of_pos hWpos]
  apply div_le_div_of_nonneg_right _ hWpos.le
  calc _ ≤ |((k : ℝ) - ((K0 : ℝ) + 1)) - (((k + 1 : ℕ) : ℝ) - ((K0 : ℝ) + 1))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = 1 := by
        rw [show ((k : ℝ) - ((K0 : ℝ) + 1)) - (((k + 1 : ℕ) : ℝ) - ((K0 : ℝ) + 1)) = -1 by
          push_cast; ring]
        simp

lemma sig_zero (K0 W k : ℕ) (hW : 1 ≤ W) (h : k + W ≤ K0 + 1 ∨ K0 + 1 + W ≤ k) :
    sig K0 W k = 0 := by
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  unfold sig
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ hWpos, one_mul]
  rcases h with h | h
  · have : (k : ℝ) + W ≤ K0 + 1 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (K0 : ℝ) + 1 + W ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

lemma sig_half (K0 V k : ℕ) (hV : 1 ≤ V) (h1 : K0 + 1 ≤ k + V) (h2 : k ≤ K0 + 1 + V) :
    1 / 2 ≤ sig K0 (2 * V) k := by
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  unfold sig
  refine le_trans ?_ (le_max_right _ _)
  have a1 : ((K0 : ℝ) + 1) ≤ k + V := by exact_mod_cast h1
  have a2 : (k : ℝ) ≤ K0 + 1 + V := by exact_mod_cast h2
  have : |(k : ℝ) - ((K0 : ℝ) + 1)| ≤ V := by rw [abs_le]; constructor <;> linarith
  have : |(k : ℝ) - ((K0 : ℝ) + 1)| / ((2 * V : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by push_cast; positivity)]; push_cast; linarith
  linarith

/-- The 1D test profile on the interior nodes. -/
noncomputable def tv (n K0 W : ℕ) : Fin (n - 1) → ℝ := fun b => sig K0 W ((b : ℕ) + 1)

lemma ext_tv (n K0 W : ℕ) (hW : 1 ≤ W) (h0 : W ≤ K0 + 1) (h1 : K0 + 1 + W ≤ n) (k : ℕ)
    (hk : k ≤ n) : L29E.ext n (tv n K0 W) k = sig K0 W k := by
  unfold L29E.ext
  split_ifs with h
  · show sig K0 W ((k - 1) + 1) = sig K0 W k
    rw [Nat.sub_add_cancel h.1]
  · symm
    apply sig_zero K0 W k hW
    omega

lemma qfT_tv (n K0 W : ℕ) (hn : 2 ≤ n) (hW : 1 ≤ W) (h0 : W ≤ K0 + 1) (h1 : K0 + 1 + W ≤ n) :
    ∑ a, tv n K0 W a * ∑ b, L29E.T n a b * tv n K0 W b ≤ 2 * n / W := by
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  rw [L29E.quad_T n hn]
  set S := Finset.Icc (K0 + 1 - W) (K0 + W)
  have hterm : ∀ k ∈ Finset.range n,
      (L29E.ext n (tv n K0 W) (k + 1) - L29E.ext n (tv n K0 W) k) ^ 2 ≤
        if k ∈ S then 1 / (W : ℝ) ^ 2 else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ext_tv n K0 W hW h0 h1 (k + 1) (by omega), ext_tv n K0 W hW h0 h1 k (by omega)]
    split_ifs with hS
    · have := sig_lip K0 W k hW
      calc (sig K0 W (k + 1) - sig K0 W k) ^ 2 = |sig K0 W (k + 1) - sig K0 W k| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (1 / (W : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = 1 / (W : ℝ) ^ 2 := by ring
    · rw [Finset.mem_Icc, not_and_or] at hS
      rw [sig_zero K0 W (k + 1) hW (by omega), sig_zero K0 W k hW (by omega)]
      norm_num
  have hcard : (Finset.range n ∩ S).card ≤ 2 * W := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
    rw [Nat.card_Icc]; omega
  calc (n : ℝ) * ∑ k ∈ Finset.range n,
        (L29E.ext n (tv n K0 W) (k + 1) - L29E.ext n (tv n K0 W) k) ^ 2
      ≤ (n : ℝ) * ∑ k ∈ Finset.range n, (if k ∈ S then 1 / (W : ℝ) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg n)
    _ = (n : ℝ) * ((Finset.range n ∩ S).card * (1 / (W : ℝ) ^ 2)) := by
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((2 * W : ℕ) * (1 / (W : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard
    _ = 2 * n / W := by push_cast; field_simp

lemma qfT_nonneg (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    0 ≤ ∑ a, v a * ∑ b, L29E.T n a b * v b := by
  have h := L29E.quad_lower n hn v
  have : 0 ≤ 1 / (n : ℝ) * ∑ a, v a ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  linarith

lemma qfM1_tv (n K0 W : ℕ) (hn : 2 ≤ n) :
    0 ≤ ∑ a, tv n K0 W a * ∑ b, L29E.M1 n a b * tv n K0 W b ∧
      ∑ a, tv n K0 W a * ∑ b, L29E.M1 n a b * tv n K0 W b ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨h1, h2⟩ := L29E.M1_quad n hn (tv n K0 W)
  have hs : 0 ≤ ∑ a, tv n K0 W a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  constructor
  · exact le_trans (mul_nonneg (by positivity) hs) h1
  · refine h2.trans ?_
    have hb : ∑ a, tv n K0 W a ^ 2 ≤ ∑ _a : Fin (n - 1), (1 : ℝ) := Finset.sum_le_sum fun a _ => by
      have := sig_nonneg K0 W ((a : ℕ) + 1)
      have := sig_le_one K0 W ((a : ℕ) + 1)
      simp only [tv]; nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hb
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc 1 / (n : ℝ) * ∑ a, tv n K0 W a ^ 2 ≤ 1 / (n : ℝ) * n :=
          mul_le_mul_of_nonneg_left (hb.trans hn1) (by positivity)
      _ = 1 := by field_simp

/-! ### The 3D product test vector -/

noncomputable def tv3 (n : ℕ) (K : Fin 3 → ℕ) (W : ℕ) : Node 3 n → ℝ :=
  fun m => ∏ j, tv n (K j) W (m j)

lemma qf_prod3 (n : ℕ) (a : Fin 3 → Fin (n - 1) → ℝ)
    (B : Fin 3 → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    ∑ m : Node 3 n, (∏ j, a j (m j)) * ∑ m' : Node 3 n, (∏ j, B j (m j) (m' j)) * ∏ j, a j (m' j) =
      ∏ j, ∑ x, a j x * ∑ y, B j x y * a j y := by
  have rhs : ∏ j, ∑ x, a j x * ∑ y, B j x y * a j y =
      ∑ m : Node 3 n, ∑ m' : Node 3 n, ∏ j, (a j (m j) * (B j (m j) (m' j) * a j (m' j))) := by
    simp_rw [Finset.mul_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.prod_sum]
  rw [rhs]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma qf_lap_tv3 (n : ℕ) (hn : 2 ≤ n) (K : Fin 3 → ℕ) (W : ℕ) (hW : 1 ≤ W)
    (h0 : ∀ j, W ≤ K j + 1) (h1 : ∀ j, K j + 1 + W ≤ n) :
    ∑ m, tv3 n K W m * ∑ m', lapMat 3 n m m' * tv3 n K W m' ≤ 6 * n / W := by
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  set Bi : Fin 3 → Fin 3 → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    fun i j => if j = i then L29E.T n else L29E.M1 n with hBi
  have hentry : ∀ m m' : Node 3 n, lapMat 3 n m m' = ∑ i, ∏ j, Bi i j (m j) (m' j) := by
    intro m m'
    rw [L29E.lap3_entry n hn]
    refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [hBi]
    split_ifs <;> rfl
  have e : ∑ m, tv3 n K W m * ∑ m', lapMat 3 n m m' * tv3 n K W m' =
      ∑ i, ∏ j, ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y := by
    calc ∑ m, tv3 n K W m * ∑ m', lapMat 3 n m m' * tv3 n K W m'
        = ∑ m, ∑ i, tv3 n K W m * ∑ m', (∏ j, Bi i j (m j) (m' j)) * tv3 n K W m' := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [hentry, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ i, ∑ m, tv3 n K W m * ∑ m', (∏ j, Bi i j (m j) (m' j)) * tv3 n K W m' :=
          Finset.sum_comm
      _ = ∑ i, ∏ j, ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y :=
          Finset.sum_congr rfl fun i _ => qf_prod3 n (fun j => tv n (K j) W) (fun j => Bi i j)
  rw [e]
  have hq : ∀ i j, 0 ≤ ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y ∧
      ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y ≤
        (if j = i then 2 * (n : ℝ) / W else (1 : ℝ)) := by
    intro i j
    simp only [hBi]
    split_ifs
    · exact ⟨qfT_nonneg n hn _, qfT_tv n (K j) W hn hW (h0 j) (h1 j)⟩
    · exact qfM1_tv n (K j) W hn
  have hprod : ∀ i, ∏ j, ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y ≤ 2 * n / W := by
    intro i
    calc ∏ j, ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y
        ≤ ∏ j, (if j = i then 2 * (n : ℝ) / W else 1) :=
          Finset.prod_le_prod (fun j _ => (hq i j).1) (fun j _ => (hq i j).2)
      _ = 2 * n / W := by
          rw [Finset.prod_ite_eq' Finset.univ i (fun _ => 2 * (n : ℝ) / W)]
          simp
  calc ∑ i, ∏ j, ∑ x, tv n (K j) W x * ∑ y, Bi i j x y * tv n (K j) W y
      ≤ ∑ _i : Fin 3, 2 * (n : ℝ) / W := Finset.sum_le_sum fun i _ => hprod i
    _ = 6 * n / W := by simp; ring

/-! ### Quadratic forms through `T_h` -/

lemma kron_mulVec (n : ℕ) (f : E3 → ℝ) (y : (Fin 3 → Fin n) × (Fin 3 → Fin 2) → ℝ) :
    (cellDiag f n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) *ᵥ y =
      fun Q => cellValue f n Q.1 * y Q := by
  funext Q
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single Q]
  · simp [Matrix.kroneckerMap_apply, cellDiag]
  · intro Q' _ hQ'
    rw [Matrix.kroneckerMap_apply]
    by_cases h1 : Q.1 = Q'.1
    · have h2 : Q.2 ≠ Q'.2 := fun h2 => hQ' (Prod.ext h1 h2).symm
      simp [Matrix.one_apply, h2]
    · simp [cellDiag, Matrix.diagonal_apply, h1]
  · simp

lemma qf_ThD (n : ℕ) (f : E3 → ℝ) (v : Node 3 n → ℝ) :
    v ⬝ᵥ (((Th n)ᵀ * (cellDiag f n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n) *ᵥ v) =
      ∑ Q, cellValue f n Q.1 * (Th n *ᵥ v) Q ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun Q _ => by ring

lemma Th_tv3 (n : ℕ) (K : Fin 3 → ℕ) (W : ℕ) (Q : (Fin 3 → Fin n) × (Fin 3 → Fin 2)) :
    (Th n *ᵥ tv3 n K W) Q = ∏ j, ∑ b, R1D n (Q.1 j, Q.2 j) b * tv n (K j) W b := by
  simp only [Matrix.mulVec, dotProduct, tv3, L29B.Th_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (j : Fin 3) (b : Fin (n - 1)) =>
    R1D n (Q.1 j, Q.2 j) b * tv n (K j) W b)).symm

lemma r1_sq_le (n K0 W : ℕ) (t : Fin n) (s : Fin 2) :
    (∑ b, R1D n (t, s) b * tv n K0 W b) ^ 2 ≤ 1 / (n : ℝ) := by
  have hq : |∑ b, R1D n (t, s) b * tv n K0 W b| ≤ Real.sqrt (1 / (n : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans
      (L29B.R1D_abs_colsum n t s))
    rw [abs_mul]
    have h0 := sig_nonneg K0 W ((b : ℕ) + 1)
    have h1 := sig_le_one K0 W ((b : ℕ) + 1)
    simp only [tv]
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  calc (∑ b, R1D n (t, s) b * tv n K0 W b) ^ 2 = |∑ b, R1D n (t, s) b * tv n K0 W b| ^ 2 :=
        (sq_abs _).symm
    _ ≤ Real.sqrt (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
    _ = 1 / (n : ℝ) := Real.sq_sqrt (by positivity)

lemma ThD_upper (n : ℕ) (hn : 1 ≤ n) (f : E3 → ℝ) (Kf : ℝ) (hf : ∀ p, cellValue f n p ≤ Kf)
    (hf0 : ∀ p, 0 ≤ cellValue f n p) (K : Fin 3 → ℕ) (W : ℕ) :
    ∑ Q, cellValue f n Q.1 * (Th n *ᵥ tv3 n K W) Q ^ 2 ≤ 8 * Kf := by
  have hKf : 0 ≤ Kf := (hf0 (fun _ => ⟨0, by omega⟩)).trans (hf _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ Q, cellValue f n Q.1 * (Th n *ᵥ tv3 n K W) Q ^ 2
      ≤ ∑ Q, Kf * (Th n *ᵥ tv3 n K W) Q ^ 2 :=
        Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)
    _ = Kf * ∏ j, ∑ t, ∑ σ, (∑ b, R1D n (t, σ) b * tv n (K j) W b) ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        simp only [Th_tv3, ← Finset.prod_pow]
        exact L29B.sum_prod3 (fun j t σ => (∑ b, R1D n (t, σ) b * tv n (K j) W b) ^ 2)
    _ ≤ Kf * ∏ _j : Fin 3, (2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hKf
        refine Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun t _ =>
          Finset.sum_nonneg fun σ _ => sq_nonneg _) (fun j _ => ?_)
        calc ∑ t : Fin n, ∑ σ : Fin 2, (∑ b, R1D n (t, σ) b * tv n (K j) W b) ^ 2
            ≤ ∑ _t : Fin n, ∑ _σ : Fin 2, 1 / (n : ℝ) :=
              Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun σ _ => r1_sq_le n (K j) W t σ
          _ = 2 := by simp; field_simp
    _ = 8 * Kf := by simp; ring

end L29F


namespace L29G
open NeutronDiffQ

lemma volume_closedCube : volume closedCube = 1 := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : closedCube = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [closedCube, closedUnitCube, Pi.le_def, forall_and]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)), MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

lemma exists_pos_point (data : NeutronData) : ∃ x ∈ closedCube, 0 < data.nuSf x := by
  by_contra h
  push Not at h
  have hset : {x | x ∈ closedCube ∧ data.nuSf x = 0} = closedCube := by
    ext x; constructor
    · exact fun hx => hx.1
    · intro hx; exact ⟨hx, le_antisymm (h x hx) (data.nuSf_nonneg x hx)⟩
  have := data.zero_fission_volume
  rw [hset, volume_closedCube, mul_one, ENNReal.one_le_ofReal] at this
  linarith [data.rho_lt_one]

/-- A box of positive size on which `νΣf` is a positive constant. -/
lemma fission_box (data : NeutronData) : ∃ fr : ℝ, 0 < fr ∧ ∃ c : Fin 3 → ℝ, ∃ w : ℝ, 0 < w ∧
    (∀ j, w ≤ c j ∧ c j + w ≤ 1) ∧
    ∀ x : E3, (∀ j, c j - w ≤ x j ∧ x j ≤ c j + w) → data.nuSf x = fr := by
  obtain ⟨x0, hx0, hpos⟩ := exists_pos_point data
  have hx0' := hx0
  rw [← data.region_cover] at hx0'
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx0'
  have hspec := L29D.ivl_spec data r
  have hint : ∀ j, ∃ y : ℝ, ∃ ε : ℝ, 0 < ε ∧ Metric.ball y ε ⊆ L29D.ivl data r j := by
    intro j
    obtain ⟨y, hy⟩ := (hspec.1 j).2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    exact ⟨y, ε, hε, hball⟩
  choose y ε hε hball using hint
  have hsub : ∀ j, ∀ z ∈ L29D.ivl data r j, 0 ≤ z ∧ z ≤ 1 := by
    intro j z hz
    let x : E3 := WithLp.toLp 2 (Function.update (fun k => y k) j z)
    have hxr : x ∈ data.region r := by
      rw [hspec.2]
      intro k
      by_cases hk : k = j
      · subst hk
        simp only [x, PiLp.toLp_apply, Function.update_self]
        exact hz
      · simp only [x, PiLp.toLp_apply, Function.update_of_ne hk]
        exact hball k (Metric.mem_ball_self (hε k))
    have hxc : x ∈ closedCube := by
      rw [← data.region_cover]; exact Set.mem_iUnion.mpr ⟨r, hxr⟩
    have := hxc j
    simpa [x] using this
  set w := min (ε 0 / 2) (min (ε 1 / 2) (ε 2 / 2)) with hwdef
  have hw : 0 < w := by
    have := hε 0; have := hε 1; have := hε 2
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hwle : ∀ j, w ≤ ε j / 2 := by
    intro j
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hbox : ∀ j t, y j - w ≤ t → t ≤ y j + w → t ∈ L29D.ivl data r j := by
    intro j t h1 h2
    apply hball j
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := hwle j; have := hε j
    constructor <;> linarith
  refine ⟨data.nuSf x0, hpos, y, w, hw, fun j => ?_, fun x hx => ?_⟩
  · have h1 := (hsub j (y j - w) (hbox j _ le_rfl (by linarith))).1
    have h2 := (hsub j (y j + w) (hbox j _ (by linarith) le_rfl)).2
    constructor <;> linarith
  · have hxr : x ∈ data.region r := by
      rw [hspec.2]; intro k; exact hbox k (x k) (hx k).1 (hx k).2
    exact data.nuSf_const r x hxr x0 hr

/-- One-dimensional lower bound on the cell coefficient of the test profile. -/
lemma r1_lower (n K0 V : ℕ) (hV : 1 ≤ V) (h0 : 2 * V ≤ K0 + 1) (h1 : K0 + 1 + 2 * V ≤ n)
    (t : Fin n) (ht1 : K0 + 1 ≤ (t : ℕ) + V) (ht2 : (t : ℕ) ≤ K0 + V) :
    1 / (4 * (n : ℝ)) ≤ (∑ b, R1D n (t, 0) b * L29F.tv n K0 (2 * V) b) ^ 2 := by
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have htn : (t : ℕ) < n - 1 := by omega
  have ht0 : 1 ≤ (t : ℕ) := by omega
  set q := Real.sqrt (1 / (n : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = 1 / n := Real.mul_self_sqrt (by positivity)
  set b1 : Fin (n - 1) := ⟨t, htn⟩
  set b2 : Fin (n - 1) := ⟨(t : ℕ) - 1, by omega⟩
  have hb12 : b1 ≠ b2 := by
    intro h; have := congrArg Fin.val h; simp [b1, b2] at this; omega
  have hnn : ∀ b, 0 ≤ R1D n (t, 0) b * L29F.tv n K0 (2 * V) b := fun b =>
    mul_nonneg (L29B.R1D_nonneg0 n t b) (L29F.sig_nonneg _ _ _)
  have hsub : ∑ b ∈ ({b1, b2} : Finset (Fin (n - 1))), R1D n (t, 0) b * L29F.tv n K0 (2 * V) b ≤
      ∑ b, R1D n (t, 0) b * L29F.tv n K0 (2 * V) b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hnn b
  rw [Finset.sum_pair hb12] at hsub
  have e1 : R1D n (t, 0) b1 = q / 2 := by
    rw [L29C.R1D_zero_eq, if_pos (Or.inl rfl)]
  have e2 : R1D n (t, 0) b2 = q / 2 := by
    rw [L29C.R1D_zero_eq, if_pos (Or.inr (by simp [b2]; omega))]
  have s1 : 1 / 2 ≤ L29F.tv n K0 (2 * V) b1 := by
    simp only [L29F.tv, b1]
    exact L29F.sig_half K0 V _ hV (by omega) (by omega)
  have s2 : 1 / 2 ≤ L29F.tv n K0 (2 * V) b2 := by
    simp only [L29F.tv, b2]
    exact L29F.sig_half K0 V _ hV (by omega) (by omega)
  rw [e1, e2] at hsub
  have hlow : q / 2 ≤ ∑ b, R1D n (t, 0) b * L29F.tv n K0 (2 * V) b := by
    have : q / 2 * (1 / 2) + q / 2 * (1 / 2) ≤
        q / 2 * L29F.tv n K0 (2 * V) b1 + q / 2 * L29F.tv n K0 (2 * V) b2 := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ q / 2)
      have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ q / 2)
      linarith
    linarith
  calc 1 / (4 * (n : ℝ)) = (q / 2) ^ 2 := by rw [div_pow, sq, hqq]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 2

lemma count_lower (n K0 V : ℕ) (h0 : 2 * V ≤ K0 + 1) (h1 : K0 + 1 + 2 * V ≤ n) :
    (2 * V : ℝ) ≤ ∑ t : Fin n,
      (if K0 + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K0 + V then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have hsub : Finset.Icc (K0 + 1 - V) (K0 + V) ⊆
      (Finset.univ.filter fun t : Fin n => K0 + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K0 + V).map
        Fin.valEmbedding := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨⟨a, by omega⟩, ⟨by simp; omega, by simp; omega⟩, rfl⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at this
  have h2 : 2 * V ≤ (Finset.univ.filter fun t : Fin n =>
      K0 + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K0 + V).card := by omega
  exact_mod_cast h2

lemma sum1d_lower (n K0 V : ℕ) (hV : 1 ≤ V) (h0 : 2 * V ≤ K0 + 1) (h1 : K0 + 1 + 2 * V ≤ n) :
    (V : ℝ) / (2 * n) ≤ ∑ t : Fin n,
      (if K0 + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K0 + V then (1 : ℝ) else 0) *
        (∑ b, R1D n (t, 0) b * L29F.tv n K0 (2 * V) b) ^ 2 := by
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (V : ℝ) / (2 * n) = (2 * V : ℝ) * (1 / (4 * n)) := by field_simp; ring
    _ ≤ (∑ t : Fin n, (if K0 + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K0 + V then (1 : ℝ) else 0)) *
          (1 / (4 * n)) :=
        mul_le_mul_of_nonneg_right (count_lower n K0 V h0 h1) (by positivity)
    _ = ∑ t : Fin n, (if K0 + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K0 + V then (1 : ℝ) else 0) *
          (1 / (4 * n)) := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun t _ => by
        split_ifs with h
        · rw [one_mul, one_mul]; exact r1_lower n K0 V hV h0 h1 t h.1 h.2
        · simp

end L29G


namespace L29H
open NeutronDiffQ

lemma fv_nonneg (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) :
    0 ≤ cellValue data.nuSf n p :=
  data.nuSf_nonneg _ (L29D.ctr_mem n hn p)

lemma fission_symm (data : NeutronData) (n : ℕ) : (fissionMat data n).IsHermitian :=
  L29E.herm_of_symm _ fun a b => by
    unfold fissionMat; congr 1; ext x; ring

lemma absorb_symm (data : NeutronData) (n : ℕ) : (absorbMat data n).IsHermitian :=
  L29E.herm_of_symm _ fun a b => by
    unfold absorbMat; congr 1; ext x; ring

lemma dot_mulVec_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ m, v m * ∑ m', M m m' * v m' := by
  simp [dotProduct, Matrix.mulVec]

lemma test_vector (data : NeutronData) : ∃ c1 : ℝ, 0 < c1 ∧ ∃ c2 : ℝ, 0 < c2 ∧ ∃ N0 : ℕ,
    ∀ n ≥ N0, IsAdmissible data n → ∃ v : Node 3 n → ℝ,
      c1 ≤ v ⬝ᵥ (fissionMat data n *ᵥ v) ∧
      v ⬝ᵥ ((stiffMat data n + absorbMat data n) *ᵥ v) ≤ c2 := by
  obtain ⟨fr, hfr, c, w, hw, hcw, hbox⟩ := L29G.fission_box data
  obtain ⟨SaK, hSaK⟩ := L29C.bounded_of_const data data.Sa data.Sa_const
  have hSaK0 : 0 ≤ SaK := (abs_nonneg _).trans (hSaK 0 (fun i => by simp))
  have hDmax := L29E.Dmax_pos data
  refine ⟨fr * (w / 16) ^ 3, by positivity, 24 * data.Dmax / w + 8 * SaK, by positivity,
    ⌈8 / w⌉₊ + 2, fun n hn hadm => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnw : 8 ≤ (n : ℝ) * w := by
    have h1 : (8 / w) ≤ (⌈8 / w⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈8 / w⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈8 / w⌉₊ ≤ n)
    have := h1.trans h2
    rw [div_le_iff₀ hw] at this; linarith
  set V := ⌊(n : ℝ) * w / 4⌋₊ with hVdef
  set K : Fin 3 → ℕ := fun j => ⌊(n : ℝ) * c j⌋₊ with hKdef
  have hV1 : (V : ℝ) ≤ n * w / 4 := Nat.floor_le (by positivity)
  have hV2 : (n : ℝ) * w / 4 - 1 < V := Nat.sub_one_lt_floor _
  have hVge : (n : ℝ) * w / 8 ≤ V := by linarith
  have hVpos : (0 : ℝ) < V := by linarith
  have hV : 1 ≤ V := by
    have : (1 : ℝ) ≤ V := by linarith
    exact_mod_cast this
  have hK1 : ∀ j, (K j : ℝ) ≤ n * c j := fun j =>
    Nat.floor_le (mul_nonneg hnpos.le (le_trans hw.le (hcw j).1))
  have hK2 : ∀ j, (n : ℝ) * c j - 1 < K j := fun j => Nat.sub_one_lt_floor _
  have h0 : ∀ j, 2 * V ≤ K j + 1 := by
    intro j
    have : ((2 * V : ℕ) : ℝ) < ((K j + 1 : ℕ) : ℝ) := by
      push_cast
      have : (n : ℝ) * w ≤ n * c j := mul_le_mul_of_nonneg_left (hcw j).1 hnpos.le
      linarith [hK2 j]
    exact_mod_cast this.le
  have h1 : ∀ j, K j + 1 + 2 * V ≤ n := by
    intro j
    have : ((K j + 1 + 2 * V : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (n : ℝ) * c j ≤ n * (1 - w) :=
        mul_le_mul_of_nonneg_left (by linarith [(hcw j).2]) hnpos.le
      linarith [hK1 j]
    exact_mod_cast this
  set v := L29F.tv3 n K (2 * V) with hv
  have hlem := NeutronDiffQ.lemma_25 data n hadm
  refine ⟨v, ?_, ?_⟩
  · -- lower bound on `vᵀ C v`
    rw [hlem.2.1, L29F.qf_ThD]
    set χ : Fin 3 → Fin n → ℝ := fun j t =>
      if K j + 1 ≤ (t : ℕ) + V ∧ (t : ℕ) ≤ K j + V then (1 : ℝ) else 0 with hχ
    set r : Fin 3 → Fin n → ℝ := fun j t =>
      ∑ b, R1D n (t, 0) b * L29F.tv n (K j) (2 * V) b with hr
    have hA : ∑ p, cellValue data.nuSf n p * (Th n *ᵥ v) (p, 0) ^ 2 ≤
        ∑ Q, cellValue data.nuSf n Q.1 * (Th n *ᵥ v) Q ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun p _ => ?_
      exact Finset.single_le_sum (f := fun s => cellValue data.nuSf n p * (Th n *ᵥ v) (p, s) ^ 2)
        (fun s _ => mul_nonneg (fv_nonneg data n hn1 p) (sq_nonneg _)) (Finset.mem_univ 0)
    have hB : ∀ p : Fin 3 → Fin n, fr * ∏ j, (χ j (p j) * r j (p j) ^ 2) ≤
        cellValue data.nuSf n p * (Th n *ᵥ v) (p, 0) ^ 2 := by
      intro p
      have hT : (Th n *ᵥ v) (p, 0) ^ 2 = ∏ j, r j (p j) ^ 2 := by
        rw [hv, L29F.Th_tv3, ← Finset.prod_pow]
        rfl
      rw [hT]
      by_cases hall : ∀ j, K j + 1 ≤ (p j : ℕ) + V ∧ (p j : ℕ) ≤ K j + V
      · have hχ1 : ∀ j, χ j (p j) = 1 := fun j => by simp only [hχ]; rw [if_pos (hall j)]
        simp only [hχ1, one_mul]
        apply le_of_eq
        congr 1
        symm
        apply hbox
        intro j
        obtain ⟨a1, a2⟩ := hall j
        have b1 : ((K j : ℕ) : ℝ) + 1 ≤ (p j : ℕ) + V := by exact_mod_cast a1
        have b2 : ((p j : ℕ) : ℝ) ≤ K j + V := by exact_mod_cast a2
        simp only [PiLp.toLp_apply]
        constructor
        · rw [le_div_iff₀ hnpos]
          have := hK2 j
          nlinarith
        · rw [div_le_iff₀ hnpos]
          have := hK1 j
          nlinarith
      · push Not at hall
        obtain ⟨j0, hj0⟩ := hall
        have hz : χ j0 (p j0) = 0 := by
          simp only [hχ]
          rw [if_neg]
          intro h; have := hj0 h.1; omega
        have : ∏ j, (χ j (p j) * r j (p j) ^ 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hz, zero_mul])
        rw [this, mul_zero]
        exact mul_nonneg (fv_nonneg data n hn1 p) (Finset.prod_nonneg fun j _ => sq_nonneg _)
    have hC : ∑ p : Fin 3 → Fin n, fr * ∏ j, (χ j (p j) * r j (p j) ^ 2) =
        fr * ∏ j, ∑ t, χ j t * r j t ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.prod_sum (fun (j : Fin 3) (t : Fin n) => χ j t * r j t ^ 2)).symm
    have hD : ∀ j, (V : ℝ) / (2 * n) ≤ ∑ t, χ j t * r j t ^ 2 := fun j =>
      L29G.sum1d_lower n (K j) V hV (h0 j) (h1 j)
    have hE : (w / 16) ^ 3 ≤ ∏ j, ∑ t, χ j t * r j t ^ 2 := by
      have hw16 : w / 16 ≤ (V : ℝ) / (2 * n) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc (w / 16) ^ 3 = ∏ _j : Fin 3, w / 16 := by rw [Finset.prod_const]; simp
        _ ≤ ∏ j, ∑ t, χ j t * r j t ^ 2 :=
          Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => hw16.trans (hD j))
    calc fr * (w / 16) ^ 3 ≤ fr * ∏ j, ∑ t, χ j t * r j t ^ 2 :=
          mul_le_mul_of_nonneg_left hE hfr.le
      _ = ∑ p : Fin 3 → Fin n, fr * ∏ j, (χ j (p j) * r j (p j) ^ 2) := hC.symm
      _ ≤ ∑ p, cellValue data.nuSf n p * (Th n *ᵥ v) (p, 0) ^ 2 := Finset.sum_le_sum fun p _ => hB p
      _ ≤ _ := hA
  · -- upper bound on `vᵀ (L + A) v`
    rw [Matrix.add_mulVec, dotProduct_add]
    have hL : v ⬝ᵥ (stiffMat data n *ᵥ v) ≤ 24 * data.Dmax / w := by
      rw [dot_mulVec_eq]
      refine (L29E.stiff_compare data n hn1 v).2.trans ?_
      have hq := L29F.qf_lap_tv3 n hn2 K (2 * V) (by omega) h0 h1
      have h6 : 6 * (n : ℝ) / ((2 * V : ℕ) : ℝ) ≤ 24 / w := by
        push_cast
        rw [div_le_div_iff₀ (by linarith) hw]
        nlinarith
      calc data.Dmax * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m'
          ≤ data.Dmax * (24 / w) := mul_le_mul_of_nonneg_left (hq.trans h6) hDmax.le
        _ = 24 * data.Dmax / w := by ring
    have hAv : v ⬝ᵥ (absorbMat data n *ᵥ v) ≤ 8 * SaK := by
      rw [hlem.1, L29F.qf_ThD]
      refine L29F.ThD_upper n hn1 data.Sa SaK (fun p => ?_) (fun p => ?_) K (2 * V)
      · exact (le_abs_self _).trans (hSaK _ (L29D.ctr_mem n hn1 p))
      · exact (data.Sa_pos _ (L29D.ctr_mem n hn1 p)).le
    linarith

/-- For top eigenvectors, `‖u‖² ≤ K h⁻³ uᵀ C u`. -/
lemma main_ratio (data : NeutronData) : ∃ Kr : ℝ, 0 < Kr ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
    IsAdmissible data n → ∀ (u : Node 3 n → ℝ) (k : ℝ), IsTopEigvec data n u k →
      u ⬝ᵥ u ≤ Kr * (n : ℝ) ^ 3 * (u ⬝ᵥ (fissionMat data n *ᵥ u)) ∧
        0 < u ⬝ᵥ (fissionMat data n *ᵥ u) := by
  obtain ⟨c1, hc1, c2, hc2, N1, htv⟩ := test_vector data
  obtain ⟨cL, CL, KL, hcL, hCL, hKL, NL, hNL⟩ := NeutronDiffQ.theorem_2 data
  obtain ⟨⟨cA, CA, hcA, hCA, NA, hNA⟩, -, -⟩ := NeutronDiffQ.theorem_3 data
  refine ⟨c2 / (c1 * cA), by positivity, max (max N1 NL) (max NA 2), fun n hn hadm u k htop => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnL : NL ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnA : NA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L := stiffMat data n
  set A := absorbMat data n
  set C := fissionMat data n
  have hLh : L.IsHermitian := L29E.stiff_symm data n
  have hAh : A.IsHermitian := absorb_symm data n
  have hCh : C.IsHermitian := fission_symm data n
  have hh3 : (0 : ℝ) < (1 / (n : ℝ)) ^ 3 := by positivity
  have qL : ∀ x : Node 3 n → ℝ, 0 ≤ x ⬝ᵥ (L *ᵥ x) := by
    intro x
    have h1 := L29A.qf_ge_eigMin hLh x
    have h2 := (hNL n hnL).1
    have h3 := L29A.dot_self_nonneg x
    have : 0 ≤ eigMin L := le_trans (by positivity) h2
    nlinarith
  have qA : ∀ x : Node 3 n → ℝ, cA * (1 / (n : ℝ)) ^ 3 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x
    have h1 := L29A.qf_ge_eigMin hAh x
    have h2 := (hNA n hnA).1
    have h3 := L29A.dot_self_nonneg x
    nlinarith
  have hBh : (L + A).IsHermitian := hLh.add hAh
  have hB : (L + A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hBh fun x hx => ?_
    simp only [star_trivial]
    rw [Matrix.add_mulVec, dotProduct_add]
    have hxx : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (L29A.dot_self_nonneg x) (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
    have := qA x
    have := qL x
    have : 0 < cA * (1 / (n : ℝ)) ^ 3 * (x ⬝ᵥ x) := by positivity
    linarith
  have hlem := NeutronDiffQ.lemma_25 data n hadm
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hCh fun x => ?_
    simp only [star_trivial]
    rw [show C = fissionMat data n from rfl, hlem.2.1, L29F.qf_ThD]
    exact Finset.sum_nonneg fun Q _ => mul_nonneg (fv_nonneg data n (by omega) Q.1) (sq_nonneg _)
  have hk : ∀ k', (∃ v : Node 3 n → ℝ, v ≠ 0 ∧ ((L + A)⁻¹ * C) *ᵥ v = k' • v) → k' ≤ k :=
    fun k' hk' => htop.2.2.2 hk'
  obtain ⟨v, hv1, hv2⟩ := htv n hn1 hadm
  have hvb := L29A.top_eig_bound (L + A) C hB hC k hk v
  have hX0 : 0 ≤ v ⬝ᵥ ((L + A) *ᵥ v) := by
    have := L29A.psd_qf hB.posSemidef v; exact this
  have hkX : c1 ≤ k * (v ⬝ᵥ ((L + A) *ᵥ v)) := hv1.trans hvb
  have hXpos : 0 < v ⬝ᵥ ((L + A) *ᵥ v) := by
    rcases hX0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hkX; linarith
  have hkpos : 0 < k := by
    by_contra hk0; push Not at hk0
    have : k * (v ⬝ᵥ ((L + A) *ᵥ v)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 hXpos.le
    linarith
  have hk0 : c1 / c2 ≤ k := by
    rw [div_le_iff₀ hc2]
    calc c1 ≤ k * (v ⬝ᵥ ((L + A) *ᵥ v)) := hkX
      _ ≤ k * c2 := mul_le_mul_of_nonneg_left hv2 hkpos.le
  -- eigen equation
  have hunit : IsUnit (L + A).det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have heig : C *ᵥ u = k • ((L + A) *ᵥ u) := by
    have h := htop.2.1
    have h2 : (L + A) *ᵥ (((L + A)⁻¹ * C) *ᵥ u) = (L + A) *ᵥ (k • u) := by
      rw [show invLAC data n = (L + A)⁻¹ * C from rfl] at h
      rw [h]
    rw [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ hunit, one_mul,
      Matrix.mulVec_smul] at h2
    exact h2
  have huC : u ⬝ᵥ (C *ᵥ u) = k * (u ⬝ᵥ ((L + A) *ᵥ u)) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have huB : cA * (1 / (n : ℝ)) ^ 3 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((L + A) *ᵥ u) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have := qA u; have := qL u; linarith
  have huu : 0 < u ⬝ᵥ u :=
    lt_of_le_of_ne (L29A.dot_self_nonneg u) (Ne.symm (dotProduct_self_eq_zero.not.mpr htop.1))
  have hCpos : 0 < u ⬝ᵥ (C *ᵥ u) := by
    rw [huC]
    have : 0 < cA * (1 / (n : ℝ)) ^ 3 * (u ⬝ᵥ u) := by positivity
    exact mul_pos hkpos (lt_of_lt_of_le this huB)
  refine ⟨?_, hCpos⟩
  -- u⬝u ≤ (c2/(c1 cA)) n³ u⬝Cu
  have e3 : (n : ℝ) ^ 3 * (1 / (n : ℝ)) ^ 3 = 1 := by field_simp
  have hmain : c1 / c2 * (cA * (1 / (n : ℝ)) ^ 3 * (u ⬝ᵥ u)) ≤ u ⬝ᵥ (C *ᵥ u) := by
    rw [huC]
    calc c1 / c2 * (cA * (1 / (n : ℝ)) ^ 3 * (u ⬝ᵥ u))
        ≤ k * (cA * (1 / (n : ℝ)) ^ 3 * (u ⬝ᵥ u)) :=
          mul_le_mul_of_nonneg_right hk0 (by positivity)
      _ ≤ k * (u ⬝ᵥ ((L + A) *ᵥ u)) := mul_le_mul_of_nonneg_left huB hkpos.le
  have hc1A : 0 < c1 * cA := by positivity
  calc u ⬝ᵥ u = c2 / (c1 * cA) * (n : ℝ) ^ 3 *
        (c1 / c2 * (cA * (1 / (n : ℝ)) ^ 3 * (u ⬝ᵥ u))) := by
        field_simp
    _ ≤ c2 / (c1 * cA) * (n : ℝ) ^ 3 * (u ⬝ᵥ (C *ᵥ u)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)

end L29H


namespace L29I
open NeutronDiffQ

noncomputable def nrm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

variable {ι : Type*} [Fintype ι]

lemma nrm_nonneg (x : ι → ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _

lemma nrm_sq (x : ι → ℝ) : nrm x ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)

lemma dot_self_nonneg' (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma abs_dot_le' (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ nrm x * nrm y := by
  unfold nrm
  rw [← Real.sqrt_mul (dot_self_nonneg' x)]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [dotProduct]
  calc (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := this
    _ = (∑ i, x i * x i) * ∑ i, y i * y i := by simp only [sq]

lemma nrm_add_le (x y : ι → ℝ) : nrm (x + y) ≤ nrm x + nrm y := by
  have h := abs_dot_le' x y
  have hx := nrm_sq x
  have hy := nrm_sq y
  have hxy := nrm_sq (x + y)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x] at hxy
  have hx0 := nrm_nonneg x
  have hy0 := nrm_nonneg y
  have hxy0 := nrm_nonneg (x + y)
  have : nrm (x + y) ^ 2 ≤ (nrm x + nrm y) ^ 2 := by
    rw [hxy]; nlinarith [abs_le.mp h]
  exact (pow_le_pow_iff_left₀ hxy0 (by positivity) two_ne_zero).mp this

lemma nrm_smul (c : ℝ) (x : ι → ℝ) : nrm (c • x) = |c| * nrm x := by
  unfold nrm
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

lemma nrm_neg (x : ι → ℝ) : nrm (-x) = nrm x := by
  unfold nrm; rw [neg_dotProduct, dotProduct_neg, neg_neg]

lemma nrm_sub_le (x y : ι → ℝ) : nrm (x - y) ≤ nrm x + nrm y := by
  rw [sub_eq_add_neg]; exact (nrm_add_le x (-y)).trans (by rw [nrm_neg])

lemma nrm_sum_le {κ : Type*} (s : Finset κ) (x : κ → ι → ℝ) :
    nrm (∑ c ∈ s, x c) ≤ ∑ c ∈ s, nrm (x c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add_le _ _).trans (by linarith)

lemma nrm_le_of_sq (x : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (h : x ⬝ᵥ x ≤ B ^ 2) : nrm x ≤ B := by
  unfold nrm
  rw [show B = Real.sqrt (B ^ 2) from (Real.sqrt_sq hB).symm]
  exact Real.sqrt_le_sqrt h

/-- Entrywise bound: zero on good indices, bounded by `D` elsewhere. -/
lemma dot_le_bad (x : ι → ℝ) (good : ι → Prop) [DecidablePred good] (D : ℝ)
    (h0 : ∀ m, good m → x m = 0) (h1 : ∀ m, |x m| ≤ D) :
    x ⬝ᵥ x ≤ ((Finset.univ.filter fun m => ¬ good m).card : ℝ) * D ^ 2 := by
  simp only [dotProduct]
  calc ∑ m, x m * x m ≤ ∑ m, (if good m then (0 : ℝ) else D ^ 2) := by
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with hg
        · rw [h0 m hg]; simp
        · rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h1 m) 2
    _ = ((Finset.univ.filter fun m => ¬ good m).card : ℝ) * D ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]

end L29I

namespace L29J
open NeutronDiffQ L29I

/-- The identity reducing the lemma to a single dot product. -/
lemma diff_identity (data : NeutronData) (n : ℕ) (u : Node 3 n → ℝ)
    (hC : (fissionMat data n).PosSemidef) (hpos : 0 < u ⬝ᵥ (fissionMat data n *ᵥ u)) :
    uniformVec n ⬝ᵥ vhat data n u - thetaH data n u =
      ((1 / Real.sqrt (Fintype.card (Node 3 n))) •
          (msqrt (fissionMat data n) *ᵥ (fun _ => (1 : ℝ))) -
        (fun m => ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x)) ⬝ᵥ u /
        Real.sqrt (u ⬝ᵥ (fissionMat data n *ᵥ u)) := by
  set C := fissionMat data n
  set S := msqrt C
  obtain ⟨hSh, -, hSS⟩ := L29A.msqrt_facts C hC
  set X := u ⬝ᵥ (C *ᵥ u)
  have hX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hpos
  have hv : vnorm (S *ᵥ u) = Real.sqrt X := by
    unfold vnorm
    congr 1
    have : ∑ i, (S *ᵥ u) i ^ 2 = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
      simp only [dotProduct, sq]
    rw [this, L29A.symm_dot hSh, Matrix.mulVec_mulVec, hSS]
  have h1 : uniformVec n ⬝ᵥ vhat data n u =
      1 / Real.sqrt (Fintype.card (Node 3 n)) * (Real.sqrt X)⁻¹ *
        ((S *ᵥ (fun _ => (1 : ℝ))) ⬝ᵥ u) := by
    unfold vhat
    rw [show msqrt (fissionMat data n) = S from rfl, hv, dotProduct_smul, smul_eq_mul,
      L29A.symm_dot hSh]
    simp only [uniformVec, dotProduct, one_mul]
    rw [← Finset.mul_sum]
    ring
  have h2 : thetaH data n u =
      (∑ m, u m * ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x) / Real.sqrt X := by
    unfold thetaH
    rw [L29C.theta_num, L29C.theta_den]
  rw [h1, h2]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have e : (fun m => ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x) ⬝ᵥ u =
      ∑ m, u m * ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  field_simp

end L29J


namespace L29K
open NeutronDiffQ L29I

lemma clean_iff {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (m : Node 3 n) :
    L29B.Clean F m ↔ L29D.Clean F m := Iff.rfl

lemma C_eq_CF (data : NeutronData) (n : ℕ) (hadm : IsAdmissible data n) (x : Node 3 n → ℝ) :
    fissionMat data n *ᵥ x = L29B.CF (cellValue data.nuSf n) x := by
  rw [(NeutronDiffQ.lemma_25 data n hadm).2.1]
  funext m
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, L29F.kron_mulVec]
  simp only [L29B.CF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Indicator of the nodes with value `c`. -/
noncomputable def ec {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (c : ℝ) : Node 3 n → ℝ :=
  fun m => if F (L29B.up m) = c then 1 else 0

lemma ec_abs {n : ℕ} (F : (Fin 3 → Fin n) → ℝ) (c : ℝ) (m : Node 3 n) : |ec F c m| ≤ 1 := by
  unfold ec; split_ifs <;> simp

lemma CF_ec_clean {n : ℕ} (hn : 1 ≤ n) (F : (Fin 3 → Fin n) → ℝ) (c : ℝ) (m : Node 3 n)
    (hm : L29B.Clean F m) : L29B.CF F (ec F c) m = c * (1 / (n : ℝ)) ^ 3 * ec F c m := by
  rw [L29B.CF_clean hn F m hm (ec F c) (ec F c m) (fun m' hm' => ?_)]
  · unfold ec
    split_ifs with h
    · rw [h]; ring
    · ring
  · unfold ec
    have : F (L29B.up m') = F (L29B.up m) := hm.2 (L29B.up m') fun j => by
      simp only [L29B.up]; have := hm' j; omega
    rw [this]

lemma sum_le_bad {α : Type*} [Fintype α] (t : α → ℝ) (good : α → Prop) [DecidablePred good]
    (D : ℝ) (h0 : ∀ m, good m → t m = 0) (h1 : ∀ m, t m ≤ D) :
    ∑ m, t m ≤ ((Finset.univ.filter fun m => ¬ good m).card : ℝ) * D := by
  calc ∑ m, t m ≤ ∑ m, (if good m then (0 : ℝ) else D) := by
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with hg
        · rw [h0 m hg]
        · exact h1 m
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- The bound for a positive value `c`. -/
lemma pos_value_bound (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (hadm : IsAdmissible data n)
    (fmax Kd : ℝ) (hfmax : ∀ p, |cellValue data.nuSf n p| ≤ fmax) (hKd : 0 ≤ Kd)
    (hdirty : ((Finset.univ.filter fun m : Node 3 n =>
      ¬ L29D.Clean (cellValue data.nuSf n) m).card : ℝ) ≤ Kd * (n : ℝ) ^ 2)
    (c : ℝ) (hc : 0 < c) (hcf : c ≤ fmax) :
    nrm (msqrt (fissionMat data n) *ᵥ ec (cellValue data.nuSf n) c -
        (Real.sqrt (1 / (n : ℝ)) ^ 3 * Real.sqrt c) • ec (cellValue data.nuSf n) c) ≤
      9 * fmax * Real.sqrt (Kd / c) * Real.sqrt (1 / (n : ℝ)) := by
  set F := cellValue data.nuSf n
  set C := fissionMat data n
  set q := Real.sqrt (1 / (n : ℝ)) with hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqq : q ^ 2 = 1 / n := Real.sq_sqrt (by positivity)
  have hfm0 : 0 ≤ fmax := hc.le.trans hcf
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (L29H.fission_symm data n) fun x => ?_
    simp only [star_trivial]
    rw [show C = fissionMat data n from rfl, (NeutronDiffQ.lemma_25 data n hadm).2.1, L29F.qf_ThD]
    exact Finset.sum_nonneg fun Q _ => mul_nonneg (L29H.fv_nonneg data n hn Q.1) (sq_nonneg _)
  obtain ⟨hSh, hSpsd, hSS⟩ := L29A.msqrt_facts C hC
  set S := msqrt C
  set e := ec F c
  set d := q ^ 3 * Real.sqrt c with hd
  have hdpos : 0 < d := by positivity
  have hd2 : d ^ 2 = c * (1 / (n : ℝ)) ^ 3 := by
    rw [hd, mul_pow, Real.sq_sqrt hc.le, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hqq]
    ring
  set y := S *ᵥ e - d • e
  have hy : y = (S - d • (1 : Matrix (Node 3 n) (Node 3 n) ℝ)) *ᵥ e := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hprod : (S + d • (1 : Matrix (Node 3 n) (Node 3 n) ℝ)) *ᵥ y = C *ᵥ e - d ^ 2 • e := by
    rw [hy, Matrix.mulVec_mulVec]
    have : (S + d • (1 : Matrix (Node 3 n) (Node 3 n) ℝ)) * (S - d • 1) = S * S - d ^ 2 • 1 := by
      simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      rw [sq]; abel
    rw [this, hSS, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbound := L29A.psd_add_bound S hSpsd d hdpos.le y
  rw [hprod] at hbound
  -- entries of `C e - d² e`
  set z := C *ᵥ e - d ^ 2 • e
  have hz0 : ∀ m, L29D.Clean F m → z m = 0 := by
    intro m hm
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [C_eq_CF data n hadm, CF_ec_clean hn F c m ((clean_iff F m).mpr hm), hd2]
    ring
  have hz1 : ∀ m, |z m| ≤ 9 * fmax * (1 / (n : ℝ)) ^ 3 := by
    intro m
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [C_eq_CF data n hadm]
    have h1 := L29B.CF_bound F fmax hfmax e (ec_abs F c) m
    have h2 : |d ^ 2 * e m| ≤ fmax * (1 / (n : ℝ)) ^ 3 := by
      rw [abs_mul, hd2, abs_of_nonneg (by positivity)]
      calc c * (1 / (n : ℝ)) ^ 3 * |e m| ≤ c * (1 / (n : ℝ)) ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ec_abs F c m) (by positivity)
        _ ≤ fmax * (1 / (n : ℝ)) ^ 3 := by nlinarith [pow_pos (div_pos one_pos hnpos) 3]
    calc |L29B.CF F e m - d ^ 2 * e m| ≤ |L29B.CF F e m| + |d ^ 2 * e m| := abs_sub _ _
      _ ≤ 8 * fmax * (1 / (n : ℝ)) ^ 3 + fmax * (1 / (n : ℝ)) ^ 3 := add_le_add h1 h2
      _ = 9 * fmax * (1 / (n : ℝ)) ^ 3 := by ring
  have hzz := dot_le_bad z (L29D.Clean F) _ hz0 hz1
  -- combine
  have hyy : d ^ 2 * (y ⬝ᵥ y) ≤ Kd * (n : ℝ) ^ 2 * (9 * fmax * (1 / (n : ℝ)) ^ 3) ^ 2 := by
    refine hbound.trans (hzz.trans ?_)
    exact mul_le_mul_of_nonneg_right hdirty (sq_nonneg _)
  apply nrm_le_of_sq y _ (by positivity)
  have hyy' : y ⬝ᵥ y ≤ Kd * (n : ℝ) ^ 2 * (9 * fmax * (1 / (n : ℝ)) ^ 3) ^ 2 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine hyy'.trans (le_of_eq ?_)
  rw [show (9 * fmax * Real.sqrt (Kd / c) * q) ^ 2 = 81 * fmax ^ 2 * (Kd / c) * (1 / (n : ℝ)) by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hqq]; ring]
  rw [hd2]
  field_simp
  ring

end L29K


namespace L29L
open NeutronDiffQ L29I L29K

lemma C_psd (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (hadm : IsAdmissible data n) :
    (fissionMat data n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (L29H.fission_symm data n) fun x => ?_
  simp only [star_trivial]
  rw [(NeutronDiffQ.lemma_25 data n hadm).2.1, L29F.qf_ThD]
  exact Finset.sum_nonneg fun Q _ => mul_nonneg (L29H.fv_nonneg data n hn Q.1) (sq_nonneg _)

open Classical in
lemma zero_value_bound (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (hadm : IsAdmissible data n)
    (fmax Kd : ℝ) (hfmax : ∀ p, |cellValue data.nuSf n p| ≤ fmax) (hfm0 : 0 ≤ fmax)
    (hKd : 0 ≤ Kd)
    (hdirty : ((Finset.univ.filter fun m : Node 3 n =>
      ¬ L29D.Clean (cellValue data.nuSf n) m).card : ℝ) ≤ Kd * (n : ℝ) ^ 2) :
    nrm (msqrt (fissionMat data n) *ᵥ ec (cellValue data.nuSf n) 0) ≤
      Real.sqrt (8 * fmax * Kd) * Real.sqrt (1 / (n : ℝ)) := by
  set F := cellValue data.nuSf n
  set C := fissionMat data n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hSh, -, hSS⟩ := L29A.msqrt_facts C (C_psd data n hn hadm)
  set S := msqrt C
  set e := ec F 0
  have hSe : (S *ᵥ e) ⬝ᵥ (S *ᵥ e) = ∑ m, e m * L29B.CF F e m := by
    rw [L29A.symm_dot hSh, Matrix.mulVec_mulVec, hSS, C_eq_CF data n hadm]
    rfl
  have h0 : ∀ m, L29D.Clean F m → e m * L29B.CF F e m = 0 := by
    intro m hm
    rw [CF_ec_clean hn F 0 m ((clean_iff F m).mpr hm)]; ring
  have h1 : ∀ m, e m * L29B.CF F e m ≤ 8 * fmax * (1 / (n : ℝ)) ^ 3 := by
    intro m
    have hb := L29B.CF_bound F fmax hfmax e (ec_abs F 0) m
    calc e m * L29B.CF F e m ≤ |e m * L29B.CF F e m| := le_abs_self _
      _ = |e m| * |L29B.CF F e m| := abs_mul _ _
      _ ≤ 1 * (8 * fmax * (1 / (n : ℝ)) ^ 3) :=
          mul_le_mul (ec_abs F 0 m) hb (abs_nonneg _) zero_le_one
      _ = 8 * fmax * (1 / (n : ℝ)) ^ 3 := one_mul _
  have hsum := sum_le_bad (fun m => e m * L29B.CF F e m) (L29D.Clean F) _ h0 h1
  apply nrm_le_of_sq _ _ (by positivity)
  rw [hSe, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine hsum.trans ?_
  calc ((Finset.univ.filter fun m => ¬ L29D.Clean F m).card : ℝ) * (8 * fmax * (1 / (n : ℝ)) ^ 3)
      ≤ Kd * (n : ℝ) ^ 2 * (8 * fmax * (1 / (n : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right hdirty (by positivity)
    _ = 8 * fmax * Kd * (1 / (n : ℝ)) := by field_simp

lemma nu_image_finite (data : NeutronData) : (data.nuSf '' closedCube).Finite := by
  have : data.nuSf '' closedCube ⊆ ⋃ r, data.nuSf '' data.region r := by
    rw [← data.region_cover, Set.image_iUnion]
  refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact data.nuSf_const r x hx y hy

open Classical in
/-- `‖C^{1/2} 1 − h^{3/2} g‖ = O(h^{1/2})`. -/
lemma sqrt_one_bound (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (hadm : IsAdmissible data n)
    (fmax Kd : ℝ) (hfmax : ∀ p, |cellValue data.nuSf n p| ≤ fmax) (hfm0 : 0 ≤ fmax)
    (hfmaxC : ∀ x ∈ closedCube, |data.nuSf x| ≤ fmax) (hKd : 0 ≤ Kd)
    (hdirty : ((Finset.univ.filter fun m : Node 3 n =>
      ¬ L29D.Clean (cellValue data.nuSf n) m).card : ℝ) ≤ Kd * (n : ℝ) ^ 2) :
    nrm (msqrt (fissionMat data n) *ᵥ (fun _ => (1 : ℝ)) -
        Real.sqrt (1 / (n : ℝ)) ^ 3 •
          (fun m : Node 3 n => Real.sqrt (cellValue data.nuSf n (L29B.up m)))) ≤
      (∑ c ∈ (nu_image_finite data).toFinset,
        (9 * fmax * Real.sqrt (Kd / c) + Real.sqrt (8 * fmax * Kd))) *
        Real.sqrt (1 / (n : ℝ)) := by
  set F := cellValue data.nuSf n
  set Vt := (nu_image_finite data).toFinset
  set q := Real.sqrt (1 / (n : ℝ))
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hmem : ∀ m : Node 3 n, F (L29B.up m) ∈ Vt := by
    intro m
    rw [Set.Finite.mem_toFinset]
    exact ⟨_, L29D.ctr_mem n hn (L29B.up m), rfl⟩
  have hVt : ∀ c ∈ Vt, 0 ≤ c ∧ c ≤ fmax := by
    intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨data.nuSf_nonneg x hx, (le_abs_self _).trans (hfmaxC x hx)⟩
  have hone : (fun _ => (1 : ℝ)) = ∑ c ∈ Vt, ec F c := by
    funext m
    rw [Finset.sum_apply]
    simp only [ec]
    rw [Finset.sum_ite_eq, if_pos (hmem m)]
  have hg : q ^ 3 • (fun m : Node 3 n => Real.sqrt (F (L29B.up m))) =
      ∑ c ∈ Vt, (q ^ 3 * Real.sqrt c) • ec F c := by
    funext m
    rw [Finset.sum_apply]
    simp only [ec, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (hmem m)]
  rw [hone, Matrix.mulVec_sum, hg, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (nrm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  obtain ⟨hc0, hcf⟩ := hVt c hc
  have hA : 0 ≤ 9 * fmax * Real.sqrt (Kd / c) * q := by positivity
  have hB : 0 ≤ Real.sqrt (8 * fmax * Kd) * q := by positivity
  rcases hc0.lt_or_eq with hcpos | hczero
  · have := pos_value_bound data n hn hadm fmax Kd hfmax hKd hdirty c hcpos hcf
    calc _ ≤ 9 * fmax * Real.sqrt (Kd / c) * q := this
      _ ≤ (9 * fmax * Real.sqrt (Kd / c) + Real.sqrt (8 * fmax * Kd)) * q := by nlinarith
  · subst hczero
    have := zero_value_bound data n hn hadm fmax Kd hfmax hfm0 hKd hdirty
    rw [Real.sqrt_zero, mul_zero, zero_smul, sub_zero]
    calc _ ≤ Real.sqrt (8 * fmax * Kd) * q := this
      _ ≤ (9 * fmax * Real.sqrt (Kd / 0) + Real.sqrt (8 * fmax * Kd)) * q := by
          simp only [div_zero, Real.sqrt_zero, mul_zero, zero_add]; exact le_refl _

end L29L


namespace L29M
open NeutronDiffQ L29I L29K

lemma card_node (n : ℕ) : (Fintype.card (Node 3 n) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ 3 := by
  simp [Node, Fintype.card_fun, Fintype.card_fin]

lemma t_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ Real.sqrt (Fintype.card (Node 3 n)) * Real.sqrt (1 / (n : ℝ)) ^ 3 ∧
    Real.sqrt (Fintype.card (Node 3 n)) * Real.sqrt (1 / (n : ℝ)) ^ 3 ≤ 1 ∧
    1 - 2 / (n : ℝ) ≤ Real.sqrt (Fintype.card (Node 3 n)) * Real.sqrt (1 / (n : ℝ)) ^ 3 ∧
    (n : ℝ) ^ 3 ≤ 8 * (Fintype.card (Node 3 n) : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [card_node, hcast]
  set r := ((n : ℝ) - 1) / n with hr
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hnpos.le
  have hr1 : r ≤ 1 := by rw [div_le_one hnpos]; linarith
  set t := Real.sqrt (((n : ℝ) - 1) ^ 3) * Real.sqrt (1 / (n : ℝ)) ^ 3 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = r ^ 3 := by
    rw [ht, mul_pow, Real.sq_sqrt (pow_nonneg (by linarith) 3), ← pow_mul,
      show 3 * 2 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity), hr]
    field_simp
  have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1
  refine ⟨ht0, ?_, ?_, ?_⟩
  · nlinarith [ht2, hr3, ht0]
  · have hr2 : 1 - 2 / (n : ℝ) ≤ r ^ 2 := by
      rw [hr, div_pow]
      rw [show 1 - 2 / (n : ℝ) = (((n : ℝ) - 1) ^ 2 - 1) / n ^ 2 by field_simp; ring]
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hr4 : r ^ 4 ≤ r ^ 3 := by
      have := pow_le_pow_of_le_one hr0 hr1 (show 3 ≤ 4 by norm_num); linarith
    have hge : r ^ 2 ≤ t := by
      by_contra h; push Not at h
      have : t ^ 2 < (r ^ 2) ^ 2 := by
        have := mul_lt_mul'' h h ht0 ht0; nlinarith
      nlinarith
    linarith
  · calc (n : ℝ) ^ 3 ≤ (2 * ((n : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hnpos.le (by linarith) 3
      _ = 8 * ((n : ℝ) - 1) ^ 3 := by ring

open Classical in
/-- `‖h^{3/2} g − √N P‖ = O(h^{1/2})`. -/
lemma gP_bound (data : NeutronData) (n : ℕ) (hn : 2 ≤ n) (hadm : IsAdmissible data n)
    (fmax Kd : ℝ) (hfmax : ∀ p, |cellValue data.nuSf n p| ≤ fmax) (hfm0 : 0 ≤ fmax)
    (hKd : 0 ≤ Kd)
    (hdirty : ((Finset.univ.filter fun m : Node 3 n =>
      ¬ L29D.Clean (cellValue data.nuSf n) m).card : ℝ) ≤ Kd * (n : ℝ) ^ 2) :
    nrm (Real.sqrt (1 / (n : ℝ)) ^ 3 •
          (fun m : Node 3 n => Real.sqrt (cellValue data.nuSf n (L29B.up m))) -
        Real.sqrt (Fintype.card (Node 3 n)) •
          (fun m => ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x)) ≤
      2 * Real.sqrt (fmax * (1 + Kd)) * Real.sqrt (1 / (n : ℝ)) := by
  set F := cellValue data.nuSf n
  set q := Real.sqrt (1 / (n : ℝ)) with hq
  set Nn := (Fintype.card (Node 3 n) : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = 1 / n := Real.sq_sqrt (by positivity)
  obtain ⟨ht0, ht1, ht2, hN8⟩ := t_bounds n hn
  set t := Real.sqrt Nn * q ^ 3 with ht
  have hFle : ∀ p, Real.sqrt (F p) ≤ Real.sqrt fmax := fun p =>
    Real.sqrt_le_sqrt ((le_abs_self _).trans (hfmax p))
  have hPf : ∀ m, (∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x) =
      q ^ 3 * ∑ p, Real.sqrt (F p) * Th n (p, 0) m := fun m => L29C.P_formula data n hadm m
  set E : Node 3 n → ℝ := q ^ 3 • (fun m : Node 3 n => Real.sqrt (F (L29B.up m))) -
    Real.sqrt Nn • (fun m => ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x) with hE
  have hEm : ∀ m, E m = q ^ 3 * Real.sqrt (F (L29B.up m)) -
      t * ∑ p, Real.sqrt (F p) * Th n (p, 0) m := by
    intro m
    simp only [hE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hPf, ht]; ring
  set a := (2 * q ^ 3 * Real.sqrt fmax / n) ^ 2
  set b := (2 * q ^ 3 * Real.sqrt fmax) ^ 2
  have hsq : ∀ m, E m ^ 2 ≤ a + (if L29D.Clean F m then 0 else b) := by
    intro m
    have hgm0 : 0 ≤ Real.sqrt (F (L29B.up m)) := Real.sqrt_nonneg _
    have hgm1 := hFle (L29B.up m)
    split_ifs with hm
    · have hPc := L29B.P_clean (fun p => Real.sqrt (F p)) (Real.sqrt (F (L29B.up m))) m
        (fun p hp => by
          rw [hm.2 p fun j => by rcases hp j with h | h <;> omega]; rfl)
      rw [hEm, hPc]
      have e : q ^ 3 * Real.sqrt (F (L29B.up m)) - t * (Real.sqrt (F (L29B.up m)) * q ^ 3) =
          q ^ 3 * Real.sqrt (F (L29B.up m)) * (1 - t) := by ring
      rw [e, add_zero]
      have h1t : 0 ≤ 1 - t := by linarith
      have h1t' : 1 - t ≤ 2 / n := by linarith
      have : q ^ 3 * Real.sqrt (F (L29B.up m)) * (1 - t) ≤ 2 * q ^ 3 * Real.sqrt fmax / n := by
        calc q ^ 3 * Real.sqrt (F (L29B.up m)) * (1 - t) ≤ q ^ 3 * Real.sqrt fmax * (2 / n) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hgm1 (by positivity)) h1t' h1t (by positivity)
          _ = 2 * q ^ 3 * Real.sqrt fmax / n := by ring
      exact pow_le_pow_left₀ (by positivity) this 2
    · have hPb := L29B.P_bound (fun p => Real.sqrt (F p)) (Real.sqrt fmax)
        (fun p => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hFle p) m
      have habs : |E m| ≤ 2 * q ^ 3 * Real.sqrt fmax := by
        rw [hEm]
        calc |q ^ 3 * Real.sqrt (F (L29B.up m)) - t * ∑ p, Real.sqrt (F p) * Th n (p, 0) m|
            ≤ |q ^ 3 * Real.sqrt (F (L29B.up m))| + |t * ∑ p, Real.sqrt (F p) * Th n (p, 0) m| :=
              abs_sub _ _
          _ ≤ q ^ 3 * Real.sqrt fmax + 1 * (Real.sqrt fmax * q ^ 3) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q ^ 3),
                abs_of_nonneg hgm0, abs_of_nonneg ht0]
              exact add_le_add (mul_le_mul_of_nonneg_left hgm1 (by positivity))
                (mul_le_mul ht1 hPb (abs_nonneg _) zero_le_one)
          _ = 2 * q ^ 3 * Real.sqrt fmax := by ring
      have : E m ^ 2 ≤ b := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have ha : 0 ≤ a := sq_nonneg _
      linarith
  have hsum : E ⬝ᵥ E ≤ Nn * a + ((Finset.univ.filter fun m => ¬ L29D.Clean F m).card : ℝ) * b := by
    simp only [dotProduct]
    calc ∑ m, E m * E m ≤ ∑ m, (a + (if L29D.Clean F m then 0 else b)) :=
          Finset.sum_le_sum fun m _ => by rw [← sq]; exact hsq m
      _ = Nn * a + ((Finset.univ.filter fun m => ¬ L29D.Clean F m).card : ℝ) * b := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  apply nrm_le_of_sq _ _ (by positivity)
  refine hsum.trans ?_
  have hNn : Nn ≤ (n : ℝ) ^ 3 := by
    rw [show Nn = ((n - 1 : ℕ) : ℝ) ^ 3 from card_node n]
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 3
  have hq6 : q ^ 6 = 1 / (n : ℝ) ^ 3 := by
    rw [show q ^ 6 = (q ^ 2) ^ 3 by ring, hqq]; field_simp
  have ha' : a = 4 * fmax * q ^ 6 / (n : ℝ) ^ 2 := by
    simp only [a]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hfm0]; ring
  have hb' : b = 4 * fmax * q ^ 6 := by
    simp only [b]; rw [mul_pow, mul_pow, Real.sq_sqrt hfm0]; ring
  rw [show (2 * Real.sqrt (fmax * (1 + Kd)) * q) ^ 2 = 2 ^ 2 * (fmax * (1 + Kd)) * (1 / n) by
    rw [mul_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ fmax * (1 + Kd) by positivity), hqq]]
  rw [ha', hb', hq6]
  have hNa : Nn * (4 * fmax * (1 / (n : ℝ) ^ 3) / (n : ℝ) ^ 2) ≤ 4 * fmax / n := by
    calc Nn * (4 * fmax * (1 / (n : ℝ) ^ 3) / (n : ℝ) ^ 2)
        ≤ (n : ℝ) ^ 3 * (4 * fmax * (1 / (n : ℝ) ^ 3) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hNn (by positivity)
      _ = 4 * fmax / (n : ℝ) ^ 2 := by field_simp
      _ ≤ 4 * fmax / n := by
          apply div_le_div_of_nonneg_left (by positivity) hnpos
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          nlinarith
  have hDb : ((Finset.univ.filter fun m => ¬ L29D.Clean F m).card : ℝ) *
      (4 * fmax * (1 / (n : ℝ) ^ 3)) ≤ 4 * fmax * Kd / n := by
    calc ((Finset.univ.filter fun m => ¬ L29D.Clean F m).card : ℝ) *
          (4 * fmax * (1 / (n : ℝ) ^ 3))
        ≤ Kd * (n : ℝ) ^ 2 * (4 * fmax * (1 / (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hdirty (by positivity)
      _ = 4 * fmax * Kd / n := by field_simp
  calc Nn * (4 * fmax * (1 / (n : ℝ) ^ 3) / (n : ℝ) ^ 2) +
        ((Finset.univ.filter fun m => ¬ L29D.Clean F m).card : ℝ) * (4 * fmax * (1 / (n : ℝ) ^ 3))
      ≤ 4 * fmax / n + 4 * fmax * Kd / n := add_le_add hNa hDb
    _ = 2 ^ 2 * (fmax * (1 + Kd)) * (1 / n) := by ring

end L29M


open NeutronDiffQ L29I in
/-- **Lemma 29** (arXiv:2604.05098v2, p. 49). In the setting of Theorem 14 (minimum eigenvalue
`λmin` of Problem 2, admissible meshes `h = 1/n`), for every eigenvector `u_h` of
`(L_h + A_h)⁻¹ C_h` with maximum eigenvalue,
`|⟨s|v̂_h⟩ − θ_h| = O(h^{1/2})` (E6), where `v̂_h = C_h^{1/2} u_h / ‖C_h^{1/2} u_h‖`,
`θ_h = ∫_Ω √f ϕ_h / ‖√f ϕ_h‖_{L²}`, `ϕ_h = Σ_m (u_h)_m φ_m` and `f = νΣf`; the constant depends
on the data, not on `h` or `u_h`. -/
theorem solution (data : NeutronData) (lamMin : ℝ)
    (hmin : IsLeast (weakEigenvalues data) lamMin) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsAdmissible data n →
      ∀ (u : Node 3 n → ℝ) (k : ℝ), IsTopEigvec data n u k →
        |uniformVec n ⬝ᵥ vhat data n u - thetaH data n u| ≤
          C * (1 / (n : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨Kr, hKr, N0, hN0⟩ := L29H.main_ratio data
  obtain ⟨Kd, hKd, hdc⟩ := L29D.dirty_count data
  obtain ⟨fmax, hfmax⟩ := L29C.bounded_of_const data data.nuSf data.nuSf_const
  have hfm0 : 0 ≤ fmax := (abs_nonneg _).trans (hfmax 0 (fun i => by simp))
  set B1 := ∑ c ∈ (L29L.nu_image_finite data).toFinset,
    (9 * fmax * Real.sqrt (Kd / c) + Real.sqrt (8 * fmax * Kd)) with hB1def
  set B2 := 2 * Real.sqrt (fmax * (1 + Kd)) with hB2def
  have hB1 : 0 ≤ B1 := Finset.sum_nonneg fun c _ => by positivity
  have hB2 : 0 ≤ B2 := by positivity
  refine ⟨3 * Real.sqrt Kr * (B1 + B2), max N0 2, fun n hn hadm u k htop => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hratio, hCpos⟩ := hN0 n (le_trans (le_max_left _ _) hn) hadm u k htop
  have hC := L29L.C_psd data n hn1 hadm
  rw [L29J.diff_identity data n u hC hCpos,
    show (1 / (n : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (1 / (n : ℝ)) from (Real.sqrt_eq_rpow _).symm]
  have hfmaxc : ∀ p, |cellValue data.nuSf n p| ≤ fmax := fun p => hfmax _ (L29D.ctr_mem n hn1 p)
  have hdirty := hdc n hn1
  have h1 := L29L.sqrt_one_bound data n hn1 hadm fmax Kd hfmaxc hfm0 hfmax hKd hdirty
  have h2 := L29M.gP_bound data n hn2 hadm fmax Kd hfmaxc hfm0 hKd hdirty
  obtain ⟨-, -, -, hN8⟩ := L29M.t_bounds n hn2
  set q := Real.sqrt (1 / (n : ℝ)) with hq
  set Nn := (Fintype.card (Node 3 n) : ℝ) with hNn
  set X := u ⬝ᵥ (fissionMat data n *ᵥ u) with hX
  set S := msqrt (fissionMat data n) with hS
  set P : Node 3 n → ℝ := fun m => ∫ x in Omega, Real.sqrt (data.nuSf x) * nodal 3 n m x with hP
  set g : Node 3 n → ℝ := fun m => Real.sqrt (cellValue data.nuSf n (L29B.up m)) with hg
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hNnpos : 0 < Nn := by
    have : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    linarith
  have hsN : 0 < Real.sqrt Nn := Real.sqrt_pos.mpr hNnpos
  have hXs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hCpos
  have hw : (1 / Real.sqrt Nn) • (S *ᵥ fun _ => (1 : ℝ)) - P =
      (1 / Real.sqrt Nn) • ((S *ᵥ fun _ => (1 : ℝ)) - q ^ 3 • g + (q ^ 3 • g - Real.sqrt Nn • P)) := by
    rw [sub_add_sub_cancel, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hsN.ne', one_smul]
  have hnw : nrm ((1 / Real.sqrt Nn) • (S *ᵥ fun _ => (1 : ℝ)) - P) ≤
      (1 / Real.sqrt Nn) * ((B1 + B2) * q) := by
    rw [hw, nrm_smul, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (nrm_add_le _ _).trans ?_
    linarith
  have hnu : nrm u ≤ Real.sqrt Kr * Real.sqrt ((n : ℝ) ^ 3) * Real.sqrt X := by
    unfold nrm
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hratio
  have h3 : Real.sqrt ((n : ℝ) ^ 3) ≤ 3 * Real.sqrt Nn := by
    have e9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [show (3 : ℝ) * Real.sqrt Nn = Real.sqrt (9 * Nn) by
      rw [Real.sqrt_mul (by norm_num), e9]]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_div, abs_of_pos hXs, div_le_iff₀ hXs]
  calc |((1 / Real.sqrt Nn) • (S *ᵥ fun _ => (1 : ℝ)) - P) ⬝ᵥ u|
      ≤ nrm ((1 / Real.sqrt Nn) • (S *ᵥ fun _ => (1 : ℝ)) - P) * nrm u := abs_dot_le' _ _
    _ ≤ (1 / Real.sqrt Nn * ((B1 + B2) * q)) *
          (Real.sqrt Kr * Real.sqrt ((n : ℝ) ^ 3) * Real.sqrt X) :=
        mul_le_mul hnw hnu (nrm_nonneg _) (by positivity)
    _ = ((B1 + B2) * q * Real.sqrt Kr * Real.sqrt X) * (Real.sqrt ((n : ℝ) ^ 3) / Real.sqrt Nn) := by
        field_simp
    _ ≤ ((B1 + B2) * q * Real.sqrt Kr * Real.sqrt X) * 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hsN]; linarith
    _ = 3 * Real.sqrt Kr * (B1 + B2) * q * Real.sqrt X := by ring
