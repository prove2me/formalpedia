-- Prove2me | solution 1 for RISRO.lemma_7_schur_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T11:11:49.473658+00:00
-- url     : https://prove2.me/submissions/6be9553c-6e6e-4f22-9d26-58be151f94c2

import Mathlib
import Definitions.hex_74.hex_04.Def_IRLSM_Convergence_Basic

open HighDimStat.MatrixRank Matrix IRLSM.Convergence

namespace RISROAux

variable {m n k : ℕ}

lemma sqrt_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hX : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hY : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have h1 : ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hX]
    exact (le_abs_self _).trans (Real.abs_le_sqrt cs)
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have e : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  linarith

lemma frob_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ p : Fin m × Fin n, (A p.1 p.2) ^ 2) := by
  unfold frobeniusNorm
  rw [Fintype.sum_prod_type]

lemma frob_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

lemma frob_add_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frob_eq, frob_eq, frob_eq]
  exact sqrt_add_le Finset.univ (fun p : Fin m × Fin n => A p.1 p.2) (fun p => B p.1 p.2)

lemma frob_sub_comm (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  unfold frobeniusNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply]
  ring

lemma frob_transpose (A : Matrix (Fin m) (Fin n) ℝ) : frobeniusNorm Aᵀ = frobeniusNorm A := by
  unfold frobeniusNorm
  rw [Finset.sum_comm]
  rfl

lemma mulVec_sq_le (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    Real.sqrt (∑ i, (A.mulVec v i) ^ 2) ≤ frobeniusNorm A * Real.sqrt (∑ j, v j ^ 2) := by
  have hmain : ∑ i, (A.mulVec v i) ^ 2 ≤ (∑ i, ∑ j, (A i j) ^ 2) * ∑ j, v j ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
  unfold frobeniusNorm
  calc Real.sqrt (∑ i, (A.mulVec v i) ^ 2)
      ≤ Real.sqrt ((∑ i, ∑ j, (A i j) ^ 2) * ∑ j, v j ^ 2) := Real.sqrt_le_sqrt hmain
    _ = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) * Real.sqrt (∑ j, v j ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) _

lemma bdd (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove (Set.range fun v : {v : Fin n → ℝ // ∑ j, (v j) ^ 2 = 1} =>
      Real.sqrt (∑ i, (A.mulVec v.1 i) ^ 2)) := by
  refine ⟨frobeniusNorm A, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h := mulVec_sq_le A v.1
  rw [v.2, Real.sqrt_one, mul_one] at h
  exact h

lemma op_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opNorm A :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

lemma le_op (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    Real.sqrt (∑ i, (A.mulVec v i) ^ 2) ≤ opNorm A * Real.sqrt (∑ j, v j ^ 2) := by
  have hS : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hc : Real.sqrt (∑ j, v j ^ 2) = 0
  · have h0 : ∑ j, v j ^ 2 = 0 := (Real.sqrt_eq_zero hS).mp hc
    have hv : v = 0 := by
      funext j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
    rw [hc, mul_zero, hv]
    simp
  · have hcpos : 0 < Real.sqrt (∑ j, v j ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hc)
    obtain ⟨c, hcdef⟩ : ∃ c, c = Real.sqrt (∑ j, v j ^ 2) := ⟨_, rfl⟩
    rw [← hcdef] at hcpos ⊢
    have hc2 : ∑ j, v j ^ 2 = c ^ 2 := by rw [hcdef, Real.sq_sqrt hS]
    have hu : ∑ j, ((c⁻¹ • v) j) ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, hc2]
      field_simp
    have h1 := le_ciSup (bdd A) ⟨c⁻¹ • v, hu⟩
    have e : Real.sqrt (∑ i, (A.mulVec (c⁻¹ • v) i) ^ 2) =
        c⁻¹ * Real.sqrt (∑ i, (A.mulVec v i) ^ 2) := by
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hcpos.le)]
    have h2 : c⁻¹ * Real.sqrt (∑ i, (A.mulVec v i) ^ 2) ≤ opNorm A := by
      rw [← e]
      exact h1
    calc Real.sqrt (∑ i, (A.mulVec v i) ^ 2)
        = c * (c⁻¹ * Real.sqrt (∑ i, (A.mulVec v i) ^ 2)) := by field_simp
      _ ≤ c * opNorm A := mul_le_mul_of_nonneg_left h2 hcpos.le
      _ = opNorm A * c := mul_comm _ _

lemma frob_mul_le_op_mul (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ opNorm A * frobeniusNorm B := by
  have hop := op_nonneg A
  have hmain : ∑ i, ∑ j, ((A * B) i j) ^ 2 ≤ opNorm A ^ 2 * ∑ i, ∑ j, (B i j) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := le_op A (fun l => B l j)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    exact h2
  unfold frobeniusNorm
  calc Real.sqrt (∑ i, ∑ j, ((A * B) i j) ^ 2)
      ≤ Real.sqrt (opNorm A ^ 2 * ∑ i, ∑ j, (B i j) ^ 2) := Real.sqrt_le_sqrt hmain
    _ = opNorm A * Real.sqrt (∑ i, ∑ j, (B i j) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hop]

lemma op_transpose_le (B : Matrix (Fin m) (Fin n) ℝ) : opNorm Bᵀ ≤ opNorm B := by
  apply Real.iSup_le _ (op_nonneg B)
  rintro ⟨u, hu⟩
  show Real.sqrt (∑ j, (Bᵀ.mulVec u j) ^ 2) ≤ opNorm B
  obtain ⟨w, hw⟩ : ∃ w, w = Bᵀ.mulVec u := ⟨_, rfl⟩
  rw [← hw]
  have hS : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have key : w ⬝ᵥ w = u ⬝ᵥ (B.mulVec w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hw]
  have h1 : Real.sqrt (∑ j, w j ^ 2) ^ 2 = ∑ i, u i * B.mulVec w i := by
    rw [Real.sq_sqrt hS]
    simp only [dotProduct] at key
    rw [← key]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∑ i, u i * B.mulVec w i ≤ Real.sqrt (∑ i, (B.mulVec w i) ^ 2) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (B.mulVec w)
    rw [hu, one_mul] at cs
    exact (le_abs_self _).trans (Real.abs_le_sqrt cs)
  have h3 := le_op B w
  by_cases h0 : Real.sqrt (∑ j, w j ^ 2) = 0
  · rw [h0]
    exact op_nonneg B
  · have hpos : 0 < Real.sqrt (∑ j, w j ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have h4 : Real.sqrt (∑ j, w j ^ 2) * Real.sqrt (∑ j, w j ^ 2) ≤
        opNorm B * Real.sqrt (∑ j, w j ^ 2) := by
      rw [← sq, h1]
      linarith
    exact le_of_mul_le_mul_right h4 hpos

lemma frob_mul_le_mul_op (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * opNorm B := by
  calc frobeniusNorm (A * B) = frobeniusNorm (A * B)ᵀ := (frob_transpose _).symm
    _ = frobeniusNorm (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ opNorm Bᵀ * frobeniusNorm Aᵀ := frob_mul_le_op_mul _ _
    _ ≤ opNorm B * frobeniusNorm A := by
        rw [frob_transpose]
        exact mul_le_mul_of_nonneg_right (op_transpose_le B) (frob_nonneg A)
    _ = frobeniusNorm A * opNorm B := mul_comm _ _

end RISROAux

theorem solution {p₁ p₂ r : ℕ}
    (F Fh : Matrix (Fin p₁) (Fin r) ℝ) (G Gh : Matrix (Fin r) (Fin r) ℝ)
    (H Hh : Matrix (Fin r) (Fin p₂) ℝ) (l₁ l₂ : ℝ)
    (hG : IsUnit G.det) (hGh : IsUnit Gh.det)
    (h₁ : opNorm (F * G⁻¹) ≤ l₁) (h₂ : opNorm (Gh⁻¹ * Hh) ≤ l₂) :
    frobeniusNorm (Fh * Gh⁻¹ * Hh - F * G⁻¹ * H) ≤
      l₂ * frobeniusNorm (Fh - F) + l₁ * frobeniusNorm (Hh - H) +
        l₁ * l₂ * frobeniusNorm (Gh - G) := by
  have g1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  have g2 : Gh * Gh⁻¹ = 1 := Matrix.mul_nonsing_inv Gh hGh
  have t : F * G⁻¹ * (G - Gh) * (Gh⁻¹ * Hh) = F * Gh⁻¹ * Hh - F * G⁻¹ * Hh := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [Matrix.mul_assoc F, g1, Matrix.mul_one, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc (F * G⁻¹) Gh, ← Matrix.mul_assoc Gh, g2, Matrix.one_mul]
  have e : Fh * Gh⁻¹ * Hh - F * G⁻¹ * H =
      (Fh - F) * (Gh⁻¹ * Hh) + F * G⁻¹ * (Hh - H) + F * G⁻¹ * (G - Gh) * (Gh⁻¹ * Hh) := by
    rw [t]
    simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    abel
  rw [e]
  have hYn := RISROAux.op_nonneg (F * G⁻¹)
  have hl1 : 0 ≤ l₁ := hYn.trans h₁
  have b1 : frobeniusNorm ((Fh - F) * (Gh⁻¹ * Hh)) ≤ l₂ * frobeniusNorm (Fh - F) :=
    (RISROAux.frob_mul_le_mul_op _ _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h₂ (RISROAux.frob_nonneg _))
  have b2 : frobeniusNorm (F * G⁻¹ * (Hh - H)) ≤ l₁ * frobeniusNorm (Hh - H) :=
    (RISROAux.frob_mul_le_op_mul _ _).trans
      (mul_le_mul_of_nonneg_right h₁ (RISROAux.frob_nonneg _))
  have b3 : frobeniusNorm (F * G⁻¹ * (G - Gh) * (Gh⁻¹ * Hh)) ≤
      l₁ * l₂ * frobeniusNorm (Gh - G) := by
    rw [Matrix.mul_assoc (F * G⁻¹)]
    have c1 := RISROAux.frob_mul_le_op_mul (F * G⁻¹) ((G - Gh) * (Gh⁻¹ * Hh))
    have c2 := RISROAux.frob_mul_le_mul_op (G - Gh) (Gh⁻¹ * Hh)
    rw [RISROAux.frob_sub_comm G Gh] at c2
    calc frobeniusNorm (F * G⁻¹ * ((G - Gh) * (Gh⁻¹ * Hh)))
        ≤ opNorm (F * G⁻¹) * frobeniusNorm ((G - Gh) * (Gh⁻¹ * Hh)) := c1
      _ ≤ l₁ * (frobeniusNorm (Gh - G) * l₂) :=
          mul_le_mul h₁ (c2.trans (mul_le_mul_of_nonneg_left h₂ (RISROAux.frob_nonneg _)))
            (RISROAux.frob_nonneg _) hl1
      _ = l₁ * l₂ * frobeniusNorm (Gh - G) := by ring
  exact (RISROAux.frob_add_le _ _).trans
    (add_le_add ((RISROAux.frob_add_le _ _).trans (add_le_add b1 b2)) b3)
