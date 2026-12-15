-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:01:47.127941+00:00
-- url     : https://prove2.me/submissions/98c0f3ba-b966-4188-ae30-09db339f24af

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace L36aux

lemma trace_re_eq {p q : Type} [Fintype p] [Fintype q] [DecidableEq q] (M : Matrix p q ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

noncomputable def Dg {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (a : n → ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((a i : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix n n ℂ)

section
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)

lemma Dg_mul (a b : n → ℝ) : Dg hA a * Dg hA b = Dg hA (fun i => a i * b i) := by
  unfold Dg
  have hu : star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  rw [show ∀ (U D1 D2 V : Matrix n n ℂ), U * D1 * V * (U * D2 * V) = U * (D1 * ((V * U) * D2)) * V
    from fun U D1 D2 V => by simp only [Matrix.mul_assoc], hu, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

lemma Dg_conj (a : n → ℝ) : (Dg hA a)ᴴ = Dg hA a := by
  unfold Dg
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

lemma Dg_trace (a : n → ℝ) : (Dg hA a).trace = ((∑ i, a i : ℝ) : ℂ) := by
  unfold Dg
  have hu : star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast; rfl

lemma Dg_one : Dg hA (fun _ => 1) = 1 := by
  unfold Dg
  have hu : (hA.eigenvectorUnitary : Matrix n n ℂ) * star (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  have : diagonal (fun _ : n => (((1 : ℝ)) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1
  rw [this, Matrix.mul_one, hu]

lemma Dg_self : A = Dg hA hA.eigenvalues := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

lemma Dg_cfc (f : ℝ → ℝ) : cfc f A = Dg hA (fun i => f (hA.eigenvalues i)) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

end

lemma frob_cs {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (X N : Matrix m n ℂ) :
    (Matrix.trace (Xᴴ * N)).re ≤
      Real.sqrt (Matrix.trace (Xᴴ * X)).re * Real.sqrt (Matrix.trace (Nᴴ * N)).re := by
  rw [trace_re_eq, trace_re_eq]
  have h1 : (Matrix.trace (Xᴴ * N)).re ≤ ∑ p : m × n, ‖X p.1 p.2‖ * ‖N p.1 p.2‖ := by
    have : Matrix.trace (Xᴴ * N) = ∑ p : m × n, star (X p.1 p.2) * N p.1 p.2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [this]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro p _
    rw [norm_mul, norm_star]
  refine h1.trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (m × n))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖N p.1 p.2‖)
  simpa [Fintype.sum_prod_type] using this

lemma proj_le {n : Type} [Fintype n] [DecidableEq n] (E Y : Matrix n n ℂ) (hE : Eᴴ = E)
    (hEE : E * E = E) (hY : Yᴴ = Y) :
    (Matrix.trace (Y * E * Y)).re ≤ (Matrix.trace (Y * Y)).re := by
  have h1 : (1 - E) * (1 - E) = 1 - E := by
    rw [mul_sub, sub_mul, sub_mul]; simp [hEE]
  have h2 : (((1 - E) * Y)ᴴ * ((1 - E) * Y)) = Y * Y - Y * E * Y := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hE, hY,
      show Y * (1 - E) * ((1 - E) * Y) = Y * ((1 - E) * (1 - E)) * Y by simp only [Matrix.mul_assoc],
      h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have h3 : 0 ≤ (Matrix.trace (((1 - E) * Y)ᴴ * ((1 - E) * Y))).re := by
    rw [trace_re_eq]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [h2, Matrix.trace_sub, Complex.sub_re] at h3
  linarith

lemma gen1 {n : Type} [Fintype n] (P Wh N : Matrix n n ℂ) :
    Matrix.trace (P * Wh * P * N) = Matrix.trace (Wh * (P * N * P)) := by
  rw [show P * Wh * P * N = P * (Wh * P * N) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc]

lemma gen2 {n : Type} [Fintype n] (P Wh W : Matrix n n ℂ) :
    Matrix.trace (P * Wh * P * (P * W * P)) = Matrix.trace (P * P * Wh * (P * P * W)) := by
  rw [show P * Wh * P * (P * W * P) = (P * Wh * (P * P) * W) * P by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm _ P]
  simp only [Matrix.mul_assoc]

lemma gen3 {n : Type} [Fintype n] (W Wh Y : Matrix n n ℂ) :
    Matrix.trace (Wh * Y * (Y * W)) = Matrix.trace (Y * (W * Wh) * Y) := by
  rw [show Wh * Y * (Y * W) = (Wh * Y * Y) * W by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm _ W,
    show W * (Wh * Y * Y) = (W * Wh * Y) * Y by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm _ Y]
  simp only [Matrix.mul_assoc]

open DupuisDecoupling.Decoupling in
theorem main {A : Type} [Fintype A] [DecidableEq A] (M σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        (rpowM σ (-1 / 4) * M * rpowM σ (-1 / 2) * Mᴴ * rpowM σ (-1 / 4)).trace.re) ∧
    rpowM σ (-1 / 4) * rpowM σ (-1 / 4) = rpowM σ (-1 / 2) := by
  have hs := hσ.isHermitian
  have hμ : ∀ i, 0 < hs.eigenvalues i := hσ.eigenvalues_pos
  set μ := hs.eigenvalues with hμdef
  set S := Dg hs (fun i => μ i ^ (-1 / 4 : ℝ)) with hSdef
  set R := Dg hs (fun i => μ i ^ (-1 / 2 : ℝ)) with hRdef
  set P := Dg hs (fun i => μ i ^ (1 / 4 : ℝ)) with hPdef
  set Y := Dg hs (fun i => μ i ^ (1 / 2 : ℝ)) with hYdef
  have hS : rpowM σ (-1 / 4) = S := by unfold rpowM; rw [Dg_cfc hs]
  have hR : rpowM σ (-1 / 2) = R := by unfold rpowM; rw [Dg_cfc hs]
  have hPS : P * S = 1 := by
    rw [hPdef, hSdef, Dg_mul]
    have : (fun i => μ i ^ (1 / 4 : ℝ) * μ i ^ (-1 / 4 : ℝ)) = fun _ => 1 := by
      funext i; rw [← Real.rpow_add (hμ i)]; norm_num
    rw [this, Dg_one]
  have hSP : S * P = 1 := by
    rw [hPdef, hSdef, Dg_mul]
    have : (fun i => μ i ^ (-1 / 4 : ℝ) * μ i ^ (1 / 4 : ℝ)) = fun _ => 1 := by
      funext i; rw [← Real.rpow_add (hμ i)]; norm_num
    rw [this, Dg_one]
  have hPP : P * P = Y := by
    rw [hPdef, hYdef, Dg_mul]
    congr 1
    funext i; rw [← Real.rpow_add (hμ i)]; norm_num
  have hYY : Y * Y = σ := by
    rw [hYdef, Dg_mul]
    have : (fun i => μ i ^ (1 / 2 : ℝ) * μ i ^ (1 / 2 : ℝ)) = μ := by
      funext i; rw [← Real.rpow_add (hμ i)]; norm_num
    rw [this]; exact (Dg_self hs).symm
  have hSS : S * S = R := by
    rw [hSdef, hRdef, Dg_mul]
    congr 1
    funext i; rw [← Real.rpow_add (hμ i)]; norm_num
  have hPh : Pᴴ = P := Dg_conj hs _
  have hSh : Sᴴ = S := Dg_conj hs _
  have hYh : Yᴴ = Y := Dg_conj hs _
  clear_value S R P Y
  refine ⟨?_, by rw [hS, hR, hSS]⟩
  rw [hS, hR]
  -- singular value data of M
  have hQ : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hQ.isHermitian
  have h0 : 0 ≤ Mᴴ * M := Matrix.nonneg_iff_posSemidef.mpr hQ
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hQ.eigenvalues_nonneg
  set lam := hH.eigenvalues with hlam
  have hQe : Mᴴ * M = Dg hH lam := Dg_self hH
  have htn : WildeQIT.traceNorm M = ∑ i, Real.sqrt (lam i) := by
    unfold WildeQIT.traceNorm
    rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc, Dg_cfc hH, Dg_trace]
    simp only [Complex.ofReal_re]
    rfl
  set g : A → ℝ := fun i => if lam i = 0 then 0 else (Real.sqrt (lam i))⁻¹ with hg
  set G := Dg hH g with hGdef
  have hGh : Gᴴ = G := Dg_conj hH _
  set W := M * G with hWdef
  clear_value W
  have hWh : Wᴴ = G * Mᴴ := by rw [hWdef, Matrix.conjTranspose_mul, hGh]
  have hsq : ∀ i, lam i ≠ 0 → (Real.sqrt (lam i))⁻¹ * lam i = Real.sqrt (lam i) := by
    intro i hi
    have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm hi)
    have hs0 : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have : lam i = Real.sqrt (lam i) * Real.sqrt (lam i) := (Real.mul_self_sqrt (hnn i)).symm
    field_simp
    nlinarith [this]
  have hWM : (Matrix.trace (Wᴴ * M)).re = WildeQIT.traceNorm M := by
    rw [hWh, Matrix.mul_assoc, hQe, hGdef, Dg_mul, Dg_trace, htn, Complex.ofReal_re]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : lam i = 0
    · simp [hg, hi]
    · simp only [hg, if_neg hi]; exact hsq i hi
  set ind : A → ℝ := fun i => g i * lam i * g i with hind
  have hPi : Wᴴ * W = Dg hH ind := by
    have e : G * (Mᴴ * M) * G = G * Dg hH lam * G := congrArg (fun Z => G * Z * G) hQe
    rw [hWh, hWdef, show G * Mᴴ * (M * G) = G * (Mᴴ * M) * G by simp only [Matrix.mul_assoc]]
    exact e.trans (by rw [hGdef, Dg_mul, Dg_mul])
  have hind1 : ∀ i, lam i ≠ 0 → ind i = 1 := by
    intro i hi
    have hpos : 0 < lam i := lt_of_le_of_ne (hnn i) (Ne.symm hi)
    have hs0 : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [hind, hg, if_neg hi]
    rw [hsq i hi]; field_simp
  have hPih : (Wᴴ * W)ᴴ = Wᴴ * W := by rw [hPi]; exact Dg_conj hH _
  have hPiPi : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    rw [hPi, Dg_mul]
    congr 1
    funext i
    by_cases hi : lam i = 0
    · simp [hind, hg, hi]
    · rw [hind1 i hi]; ring
  have hWPi : W * (Wᴴ * W) = W := by
    rw [hPi]
    conv_lhs => rw [hWdef, Matrix.mul_assoc, hGdef, Dg_mul]
    rw [hWdef, hGdef]
    congr 2
    funext i
    by_cases hi : lam i = 0
    · simp [hind, hg, hi]
    · rw [hind1 i hi]; ring
  have hEh : (W * Wᴴ)ᴴ = W * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEE : (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
    rw [show W * Wᴴ * (W * Wᴴ) = (W * (Wᴴ * W)) * Wᴴ by simp only [Matrix.mul_assoc], hWPi]
  -- the main chain
  set N := S * M * S with hNdef
  clear_value N
  have hM : M = P * N * P := by
    rw [hNdef, show P * (S * M * S) * P = (P * S) * M * (S * P) by simp only [Matrix.mul_assoc],
      hPS, hSP, Matrix.one_mul, Matrix.mul_one]
  set X := P * W * P with hXdef
  clear_value X
  have hXh : Xᴴ = P * Wᴴ * P := by
    rw [hXdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
  have key1 : Matrix.trace (Wᴴ * M) = Matrix.trace (Xᴴ * N) := by
    rw [hXh, gen1]
    conv_rhs => rw [← hM]
  have hYYnn : 0 ≤ (Matrix.trace (Y * Y)).re := by
    have : Y * Y = Yᴴ * Y := by rw [hYh]
    rw [this, trace_re_eq]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have key2 : (Matrix.trace (Xᴴ * X)).re ≤ σ.trace.re := by
    have e1 : Matrix.trace (Xᴴ * X) = Matrix.trace ((W * Y)ᴴ * (Y * W)) := by
      rw [hXh, hXdef, Matrix.conjTranspose_mul, hYh, gen2, hPP]
    have e2 : (Matrix.trace ((W * Y)ᴴ * (W * Y))).re ≤ (Matrix.trace (Y * Y)).re := by
      rw [Matrix.conjTranspose_mul, hYh,
        show Y * Wᴴ * (W * Y) = Y * (Wᴴ * W) * Y by simp only [Matrix.mul_assoc]]
      exact proj_le _ _ hPih hPiPi hYh
    have e3 : (Matrix.trace ((Y * W)ᴴ * (Y * W))).re ≤ (Matrix.trace (Y * Y)).re := by
      rw [Matrix.conjTranspose_mul, hYh, gen3]
      exact proj_le _ _ hEh hEE hYh
    rw [e1]
    refine (frob_cs _ _).trans ?_
    rw [← hYY]
    calc _ ≤ Real.sqrt (Matrix.trace (Y * Y)).re * Real.sqrt (Matrix.trace (Y * Y)).re :=
          mul_le_mul (Real.sqrt_le_sqrt e2) (Real.sqrt_le_sqrt e3) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hYYnn
  have key3 : Matrix.trace (Nᴴ * N) = Matrix.trace (S * M * R * Mᴴ * S) := by
    rw [Matrix.trace_mul_comm Nᴴ N, hNdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh,
      ← hSS]
    simp only [Matrix.mul_assoc]
  have hσnn : 0 ≤ σ.trace.re := by rw [← hYY]; exact hYYnn
  rw [← hWM, key1, Real.sqrt_mul hσnn, ← key3]
  refine (frob_cs _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt key2) (Real.sqrt_nonneg _)

end L36aux

open DupuisDecoupling.Decoupling in
theorem solution {A : Type} [Fintype A] [DecidableEq A] (M σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        (rpowM σ (-1 / 4) * M * rpowM σ (-1 / 2) * Mᴴ * rpowM σ (-1 / 4)).trace.re) ∧
      (M.IsHermitian → WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        ((rpowM σ (-1 / 4) * M * rpowM σ (-1 / 4)) ^ 2).trace.re)) := by
  obtain ⟨h1, h2⟩ := L36aux.main M σ hσ
  refine ⟨h1, fun hM => ?_⟩
  have : (rpowM σ (-1 / 4) * M * rpowM σ (-1 / 4)) ^ 2 =
      rpowM σ (-1 / 4) * M * rpowM σ (-1 / 2) * Mᴴ * rpowM σ (-1 / 4) := by
    rw [hM.eq, ← h2, sq]
    simp only [Matrix.mul_assoc]
  rw [this]
  exact h1
