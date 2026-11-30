-- Prove2me | solution 1 for BosonicResources.passive_iff_williamson
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T10:33:16.705806+00:00
-- url     : https://prove2.me/submissions/e83d443a-41ef-47fc-9bbc-7c44aa47d212

import Mathlib
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive
import Definitions.hex_2b.hex_bc.Def_AgnGaussTomo_IsWilliamson
import Theorems.hex_ce.hex_b0.Thm_BosonicResources_passive_gauge_invariance
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
  (GaussianAt CompleteMoments oscillatorCharacteristic oscillatorWeylKernel meanForm varianceForm)

/-!
# Passive Gaussian states: zero mean and a Williamson form with an orthogonal symplectic matrix

`IsPassive ρ` (Gaussian and block diagonal in the total photon number) is equivalent to: `ρ` is a zero-mean
Gaussian state whose covariance matrix is `Σ = K diag(d, d) Kᵀ` with `d > 0` and `K` symplectic *and* orthogonal.

Both directions pass through the *gauge invariance* of the covariance matrix,
`Σ_qq = Σ_pp` and `Σ_qp = −Σ_pq` (i.e. `Σ` commutes with `J`).

* **(→)**  By `passive_gauge_invariance` a passive state has zero mean and a gauge-invariant `Σ`, and `Σ` is
  positive definite (`gaussian_overlap`).  A gauge-invariant `Σ` is the real form
  `realify C = [[Re C, −Im C], [Im C, Re C]]` of the Hermitian matrix `C = Σ_qq + i Σ_pq`.  The map `realify` is a
  unital ring homomorphism with `realify (Hᴴ) = (realify H)ᵀ`, `realify (diag c) = diag (c, c)` and
  `realify (i·1) = J`.  The spectral theorem `C = W diag(c) Wᴴ` (`W` unitary) therefore gives
  `Σ = K diag(c, c) Kᵀ` with `K = realify W` orthogonal (`K Kᵀ = realify (W Wᴴ) = 1`) and symplectic
  (`K J Kᵀ = realify (W (i·1) Wᴴ) = J`); `c > 0` because `diag(c, c) = Kᵀ Σ K` is positive definite.
* **(←)**  If `Σ = K diag(d, d) Kᵀ` with `K` orthogonal and symplectic, then `K`, `Kᵀ` and `diag(d, d)` commute
  with `J`, so `Σ` is gauge invariant.  Then the covariance quadratic form is invariant under every phase rotation
  `R_w` (`w = c + i s` unimodular; `q_j ↦ c q_j − s p_j`, `p_j ↦ s q_j + c p_j`), so the characteristic function of
  the zero-mean Gaussian state `ρ` satisfies `χ_ρ(R_w ξ) = χ_ρ(ξ)`.  On the other hand the finite Fock-matrix formula
  of the displacement operator gives `⟨u|W(R_w ξ)|v⟩ = w^{|u|} (conj w)^{|v|} ⟨u|W(ξ)|v⟩`, so `χ_ρ(R_{conj w} ξ)` is
  the characteristic function of the rotated state `ρ_w(u, v) = w^{|u|} ρ(u, v) (conj w)^{|v|}`, which is again a
  density operator.  A state is determined by its characteristic function (`state_ext_characteristic`), hence
  `ρ_w = ρ` for every unimodular `w`.  For `|u| ≠ |v|` choose `w = e^{iπ/(|u|−|v|)}`: then
  `w^{|u|} (conj w)^{|v|} = −1`, so `−ρ(u, v) = ρ(u, v)`, i.e. `ρ(u, v) = 0`.
-/

/-! ### Part A: the real form of a complex matrix -/

/-- The real `2n × 2n` form `[[Re H, −Im H], [Im H, Re H]]` of a complex `n × n` matrix. -/
private def realify {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (H.map Complex.re) (-(H.map Complex.im)) (H.map Complex.im) (H.map Complex.re)

/-- `realify` is multiplicative. -/
private lemma realify_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    realify (A * B) = realify A * realify B := by
  unfold realify
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;>
  · ext j k
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

private lemma realify_one {n : ℕ} : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold realify
  rw [← Matrix.fromBlocks_one]
  congr 1 <;>
  · ext j k
    by_cases h : j = k <;> simp [h, Matrix.one_apply]

/-- The real form of the conjugate transpose is the transpose of the real form. -/
private lemma realify_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    realify Aᴴ = (realify A)ᵀ := by
  ext a b
  rcases a with j | j <;> rcases b with k | k <;> simp [realify, Matrix.conjTranspose_apply]

/-- The real form of a real diagonal matrix `diag(c)` is `diag(c, c)`. -/
private lemma realify_diagonal {n : ℕ} (c : Fin n → ℝ) :
    realify (Matrix.diagonal fun i => ((c i : ℝ) : ℂ)) = Matrix.diagonal (Sum.elim c c) := by
  unfold realify
  rw [← Matrix.fromBlocks_diagonal]
  congr 1 <;>
  · ext j k
    by_cases h : j = k <;> simp [h]

/-- The real form of `i·1` is the symplectic matrix `J = [[0, −1], [1, 0]]`. -/
private lemma realify_I {n : ℕ} :
    realify (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Matrix.J (Fin n) ℝ := by
  unfold realify Matrix.J
  congr 1 <;>
  · ext j k
    by_cases h : j = k <;> simp [h, Matrix.one_apply]

/-! ### Part B: a gauge-invariant positive definite matrix has an orthogonal symplectic Williamson form -/

/-- Unitary diagonalization of a Hermitian matrix. -/
private lemma diag_data {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      D = U * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)) * Uᴴ := by
  obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin n) (Fin n) ℂ,
      V = (hD.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := ⟨_, rfl⟩
  have hV1 : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose, hVdef]
    exact Unitary.coe_star_mul_self _
  have hV2 : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, hVdef]
    exact Unitary.coe_mul_star_self _
  have hspec : D = V * Matrix.diagonal (fun i => ((hD.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
    have h := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hVdef, ← Matrix.star_eq_conjTranspose]
    exact h
  exact ⟨V, hD.eigenvalues, hV1, hV2, hspec⟩

/-- **Forward direction, linear algebra.** A positive definite real matrix `S` with `S_qq = S_pp` and
`S_qp = −S_pq` is `K diag(d, d) Kᵀ` with `K` orthogonal and symplectic and `d > 0`. -/
private lemma williamson_of_gauge {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hS : S.PosDef)
    (hqq : ∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k))
    (hqp : ∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) :
    ∃ (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (d : Fin n → ℝ),
      AgnGaussTomo.IsWilliamson S K d ∧ K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  have hsym : ∀ a b, S a b = S b a := by
    intro a b
    have h := congrFun (congrFun hS.isHermitian.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  -- the complex matrix `C = S_qq + i S_pq`, whose real form is `S`
  obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin n) (Fin n) ℂ, C = fun j k =>
      (S (Sum.inl j) (Sum.inl k) : ℂ) + Complex.I * (S (Sum.inr j) (Sum.inl k) : ℂ) := ⟨_, rfl⟩
  have hCapp : ∀ j k, C j k =
      (S (Sum.inl j) (Sum.inl k) : ℂ) + Complex.I * (S (Sum.inr j) (Sum.inl k) : ℂ) := by
    intro j k
    rw [hCdef]
  have hreal : realify C = S := by
    ext a b
    rcases a with j | j <;> rcases b with k | k <;>
      simp [realify, Matrix.map_apply, hCapp, hqq, hqp]
  have hCh : C.IsHermitian := by
    ext j k
    rw [Matrix.conjTranspose_apply, hCapp, hCapp]
    have h1 : S (Sum.inr k) (Sum.inl j) = -S (Sum.inr j) (Sum.inl k) := by
      rw [← hqp, hsym]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [hsym (Sum.inl k) (Sum.inl j), h1]
    push_cast
    ring
  -- spectral theorem for `C`, transported by `realify`
  obtain ⟨W, c, hW1, hW2, hCe⟩ := diag_data C hCh
  have hK1 : (realify W)ᵀ * realify W = 1 := by
    rw [← realify_conjTranspose, ← realify_mul, hW1, realify_one]
  have hK2 : realify W * (realify W)ᵀ = 1 := by
    rw [← realify_conjTranspose, ← realify_mul, hW2, realify_one]
  have hSK : S = realify W * Matrix.diagonal (Sum.elim c c) * (realify W)ᵀ := by
    rw [← hreal, hCe, realify_mul, realify_mul, realify_diagonal, realify_conjTranspose]
  -- the eigenvalues are positive: `diag(c, c) = Kᵀ S K` is positive definite
  have hpos : ∀ j, 0 < c j := by
    have hinj : Function.Injective (realify W).mulVec :=
      Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hK1))
    have hpd := hS.conjTranspose_mul_mul_same hinj
    have e : (realify W)ᴴ * S * realify W = Matrix.diagonal (Sum.elim c c) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSK]
      have h' : (realify W)ᵀ * (realify W * Matrix.diagonal (Sum.elim c c) * (realify W)ᵀ) *
          realify W = ((realify W)ᵀ * realify W) * Matrix.diagonal (Sum.elim c c) *
            ((realify W)ᵀ * realify W) := by
        simp only [Matrix.mul_assoc]
      rw [h', hK1, Matrix.one_mul, Matrix.mul_one]
    rw [e] at hpd
    intro j
    have h := hpd.diag_pos (i := Sum.inl j)
    simpa using h
  refine ⟨realify W, c, ⟨?_, hpos, hSK⟩, (Matrix.mem_orthogonalGroup_iff _ _).mpr hK2⟩
  -- `K J Kᵀ = realify (W (i·1) Wᴴ) = realify (i·1) = J`
  rw [SymplecticGroup.mem_iff, ← realify_I, ← realify_conjTranspose, ← realify_mul, ← realify_mul]
  congr 1
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW2]

/-! ### Part C: phase rotations of the Weyl kernel and of the covariance form -/

private lemma unimodular_mul_star {w : ℂ} (hw : Complex.normSq w = 1) : w * star w = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hw, Complex.ofReal_one]

private lemma normSq_star_eq_one {w : ℂ} (hw : Complex.normSq w = 1) :
    Complex.normSq (star w) = 1 := by
  rw [Complex.star_def, Complex.normSq_conj]
  exact hw

/-- `⟨m|D(wz)|k⟩ = w^m (conj w)^k ⟨m|D(z)|k⟩` for a unimodular `w`: the displacement by `wz` is the displacement by
`z` conjugated with the phase rotation `w^{n̂}`. -/
private lemma displacementMatrix_phase {w : ℂ} (hw : Complex.normSq w = 1) (z : ℂ) (m k : ℕ) :
    displacementMatrix (w * z) m k = w ^ m * (star w) ^ k * displacementMatrix z m k := by
  unfold displacementMatrix
  have hns : Complex.normSq (w * z) = Complex.normSq z := by
    rw [map_mul, hw, one_mul]
  rw [hns, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ min m k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm : j ≤ m := le_trans hj' (min_le_left _ _)
  have hjk : j ≤ k := le_trans hj' (min_le_right _ _)
  have hI : w ^ j * (star w) ^ j = 1 := by
    rw [← mul_pow, unimodular_mul_star hw, one_pow]
  have hm : w ^ m = w ^ (m - j) * w ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  have hk : (star w) ^ k = (star w) ^ (k - j) * (star w) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  have h1 : w ^ m * (star w) ^ k = w ^ (m - j) * (star w) ^ (k - j) := by
    rw [hm, hk]
    calc w ^ (m - j) * w ^ j * ((star w) ^ (k - j) * (star w) ^ j)
        = w ^ (m - j) * (star w) ^ (k - j) * (w ^ j * (star w) ^ j) := by ring
      _ = w ^ (m - j) * (star w) ^ (k - j) := by rw [hI, mul_one]
  have h2 : -star (w * z) = (star w) * (-star z) := by
    simp
  rw [h2, mul_pow, mul_pow, h1]
  ring

/-- The phase rotation `R_w` of phase space by the unimodular number `w = c + i s`:
`q_j ↦ c q_j − s p_j`, `p_j ↦ s q_j + c p_j`. -/
private noncomputable def rot {n : ℕ} (w : ℂ) (ξ : Fin n × Fin 2 → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then w.re * ξ (a.1, 0) - w.im * ξ (a.1, 1)
    else w.im * ξ (a.1, 0) + w.re * ξ (a.1, 1)

private lemma rot_zero {n : ℕ} (w : ℂ) (ξ : Fin n × Fin 2 → ℝ) (j : Fin n) :
    rot w ξ (j, 0) = w.re * ξ (j, 0) - w.im * ξ (j, 1) := by simp [rot]

private lemma rot_one {n : ℕ} (w : ℂ) (ξ : Fin n × Fin 2 → ℝ) (j : Fin n) :
    rot w ξ (j, 1) = w.im * ξ (j, 0) + w.re * ξ (j, 1) := by simp [rot]

/-- The Weyl kernel at the rotated argument: `⟨u|W(R_w ξ)|v⟩ = w^{|u|} (conj w)^{|v|} ⟨u|W(ξ)|v⟩`. -/
private lemma weylKernel_rot {n : ℕ} {w : ℂ} (hw : Complex.normSq w = 1) (ξ : Fin n × Fin 2 → ℝ)
    (u v : Occupation (Fin n)) :
    oscillatorWeylKernel (rot w ξ) u v =
      w ^ (∑ i, u i) * (star w) ^ (∑ i, v i) * oscillatorWeylKernel ξ u v := by
  unfold oscillatorWeylKernel
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← displacementMatrix_phase hw]
  congr 1
  rw [rot_zero, rot_one, ← mul_div_assoc]
  congr 1
  have hw' : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  rw [hw']
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  push_cast
  linear_combination (-(w.im : ℂ) * (ξ (j, 0) : ℂ)) * Complex.I_mul_I

/-- The covariance quadratic form of a gauge-invariant covariance matrix is invariant under phase rotations. -/
private lemma varianceForm_rot {n : ℕ} (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (h1 : ∀ j k : Fin n, γ (j, 0) (k, 0) = γ (j, 1) (k, 1))
    (h2 : ∀ j k : Fin n, γ (j, 0) (k, 1) = -γ (j, 1) (k, 0))
    {w : ℂ} (hw : Complex.normSq w = 1) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm γ (rot w ξ) = varianceForm γ ξ := by
  have hw' : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply]
    exact hw
  unfold varianceForm
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, rot_zero, rot_one, h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (γ (j, 1) (k, 1) * (ξ (j, 0) * ξ (k, 0) + ξ (j, 1) * ξ (k, 1)) +
    γ (j, 1) (k, 0) * (ξ (j, 1) * ξ (k, 0) - ξ (j, 0) * ξ (k, 1))) * hw'

/-- A zero-mean Gaussian characteristic function with a gauge-invariant covariance matrix is invariant under
phase rotations. -/
private lemma characteristic_rot_of_gauge {n : ℕ}
    {rho : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    {d : Fin n × Fin 2 → ℝ} {γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hchar : ∀ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic rho ξ = Complex.exp
      (((-varianceForm γ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm d ξ : ℂ)))
    (hd : ∀ a, d a = 0)
    (h1 : ∀ j k : Fin n, γ (j, 0) (k, 0) = γ (j, 1) (k, 1))
    (h2 : ∀ j k : Fin n, γ (j, 0) (k, 1) = -γ (j, 1) (k, 0))
    {w : ℂ} (hw : Complex.normSq w = 1) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic rho (rot w ξ) = oscillatorCharacteristic rho ξ := by
  have hm : ∀ η : Fin n × Fin 2 → ℝ, meanForm d η = 0 := by
    intro η
    simp [meanForm, hd]
  rw [hchar, hchar, varianceForm_rot γ h1 h2 hw, hm, hm]

/-! ### Part D: the rotated state -/

/-- Multiplication of a vector of `ℓ²(I)` by a family of unimodular phases. -/
private def phaseVec {I : Type} (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1) (f : Hilbert I) : Hilbert I :=
  ⟨fun i => g i * f i, memℓp_gen (by
    have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa [norm_mul, hg] using h)⟩

private lemma phaseVec_apply {I : Type} (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1) (f : Hilbert I) (i : I) :
    phaseVec g hg f i = g i * f i := rfl

private lemma norm_phaseVec {I : Type} (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1) (f : Hilbert I) :
    ‖phaseVec g hg f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (phaseVec g hg f), lp.norm_eq_tsum_rpow (by norm_num) f]
  congr 1
  refine tsum_congr fun i => ?_
  rw [phaseVec_apply, norm_mul, hg, one_mul]

/-- Conjugating a density array with a diagonal unitary gives a density array. -/
private lemma isDensity_phase {I : Type} (g : I → ℂ) (hg : ∀ i, ‖g i‖ = 1) {X : Matrix I I ℂ}
    (hX : IsDensity X) : IsDensity (fun i j : I => g i * X i j * star (g j)) := by
  obtain ⟨⟨ex⟩, hpos, hsum, htr⟩ := hX
  have hgg : ∀ i, g i * star (g i) = 1 := by
    intro i
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hg]
    simp
  have hdiag : ∀ i, (g i * X i i * star (g i)).re = (X i i).re := by
    intro i
    have h : g i * X i i * star (g i) = X i i := by
      calc g i * X i i * star (g i) = X i i * (g i * star (g i)) := by ring
        _ = X i i := by rw [hgg, mul_one]
    rw [h]
  refine ⟨⟨{
    left := fun n => phaseVec g hg (ex.left n)
    right := fun n => phaseVec g hg (ex.right n)
    summable := by simpa [norm_phaseVec] using ex.summable
    coefficients := fun i j => by
      rw [ex.coefficients i j, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      rw [phaseVec_apply, phaseVec_apply, star_mul']
      ring }⟩, ?_, ?_, ?_⟩
  · intro s z
    have h := hpos s (fun i => star (g i) * z i)
    have e : ∑ i ∈ s, ∑ j ∈ s, star (z i) * (g i * X i j * star (g j)) * z j =
        ∑ i ∈ s, ∑ j ∈ s, star (star (g i) * z i) * X i j * (star (g j) * z j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', star_star]
      ring
    rw [e]
    exact h
  · have e : (fun i => (g i * X i i * star (g i)).re) = fun i => (X i i).re := funext hdiag
    show Summable (fun i => (g i * X i i * star (g i)).re)
    rw [e]
    exact hsum
  · show (∑' i, (g i * X i i * star (g i)).re) = 1
    rw [tsum_congr hdiag]
    exact htr

/-- The array `ρ_w(u, v) = w^{|u|} ρ(u, v) (conj w)^{|v|}` of the rotated state `w^{N̂} ρ w^{−N̂}`. -/
private def rotArray {n : ℕ} (w : ℂ) (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) :
    Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ :=
  fun u v => w ^ (∑ i, u i) * X u v * star (w ^ (∑ i, v i))

/-- The rotated array of a density array is a density array. -/
private lemma isDensity_rotArray {n : ℕ} {w : ℂ} (hw : Complex.normSq w = 1)
    {X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ} (hX : IsDensity X) :
    IsDensity (rotArray w X) := by
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, hw, Real.sqrt_one]
  exact isDensity_phase (fun u : Occupation (Fin n) => w ^ (∑ i, u i))
    (fun u => by rw [norm_pow, hnorm, one_pow]) hX

/-- The characteristic function of the rotated state is the characteristic function at the rotated argument: the
two double series agree term by term. -/
private lemma characteristic_rotArray {n : ℕ} {w : ℂ} (hw : Complex.normSq w = 1)
    (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (rotArray w X) ξ = oscillatorCharacteristic X (rot (star w) ξ) := by
  unfold oscillatorCharacteristic
  refine tsum_congr fun u => tsum_congr fun v => ?_
  rw [weylKernel_rot (normSq_star_eq_one hw) ξ v u, star_star]
  unfold rotArray
  rw [star_pow]
  ring

/-- For `a ≠ b` there is a unimodular `w` with `w^a (conj w)^b = −1` (namely `w = e^{iπ/(a−b)}`). -/
private lemma exists_phase (a b : ℕ) (hab : a ≠ b) :
    ∃ w : ℂ, Complex.normSq w = 1 ∧ w ^ a * (star w) ^ b = -1 := by
  have hne : ((a : ℝ) - (b : ℝ)) ≠ 0 := by
    intro h
    exact hab (by exact_mod_cast sub_eq_zero.mp h)
  have hne' : (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  refine ⟨Complex.exp (((Real.pi / ((a : ℝ) - (b : ℝ)) : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    have e : (a : ℂ) * (((Real.pi / ((a : ℝ) - (b : ℝ)) : ℝ) : ℂ) * Complex.I) +
        (b : ℂ) * (starRingEnd ℂ) (((Real.pi / ((a : ℝ) - (b : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast at hne' ⊢
      field_simp
      ring
    rw [e, Complex.exp_pi_mul_I]

/-- **Backward direction, analytic part.** A zero-mean Gaussian state whose covariance matrix is gauge invariant
(`Σ_qq = Σ_pp`, `Σ_qp = −Σ_pq`) is block diagonal in the total photon number. -/
private lemma blockDiag_of_gauge {n : ℕ} (ρ : State (Occupation (Fin n)))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hG : IsGaussianState ρ 0 S)
    (hqq : ∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k))
    (hqp : ∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) :
    ∀ u v : Occupation (Fin n), ∑ i, u i ≠ ∑ i, v i → ρ.coefficients u v = 0 := by
  obtain ⟨-, hchar⟩ := hG
  -- the rotated state has the same characteristic function as `ρ`, hence it is `ρ`
  have hinv : ∀ w : ℂ, Complex.normSq w = 1 → rotArray w ρ.coefficients = ρ.coefficients := by
    intro w hw
    refine state_ext_characteristic ⟨rotArray w ρ.coefficients, isDensity_rotArray hw ρ.density⟩ ρ
      fun ξ => ?_
    show oscillatorCharacteristic (rotArray w ρ.coefficients) ξ =
      oscillatorCharacteristic ρ.coefficients ξ
    rw [characteristic_rotArray hw]
    exact characteristic_rot_of_gauge hchar (fun _ => rfl) (fun j k => by simp [hqq])
      (fun j k => by simp [hqp]) (normSq_star_eq_one hw) ξ
  -- choose the phase `w` with `w^{|u|} (conj w)^{|v|} = −1`
  intro u v huv
  obtain ⟨w, hw, hw1⟩ := exists_phase _ _ huv
  have h := congrFun (congrFun (hinv w hw) u) v
  unfold rotArray at h
  rw [star_pow] at h
  have h3 : w ^ (∑ i, u i) * ρ.coefficients u v * star w ^ (∑ i, v i) =
      (w ^ (∑ i, u i) * star w ^ (∑ i, v i)) * ρ.coefficients u v := by ring
  rw [h3, hw1] at h
  linear_combination (-1 / 2 : ℂ) * h

/-! ### Part E: a Williamson form with an orthogonal symplectic matrix is gauge invariant -/

/-- **Backward direction, linear algebra.** If `S = K diag(d, d) Kᵀ` with `K` symplectic and orthogonal, then `S`
commutes with `J`, i.e. `S_qq = S_pp` and `S_qp = −S_pq`. -/
private lemma gauge_of_williamson {n : ℕ} (S K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (d : Fin n → ℝ) (hW : AgnGaussTomo.IsWilliamson S K d)
    (hK : K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    (∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k)) ∧
      (∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) := by
  obtain ⟨hsp, -, hS⟩ := hW
  rw [SymplecticGroup.mem_iff] at hsp
  have h2 : Kᵀ * K = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hK
  -- `K`, `Kᵀ` and `diag(d, d)` commute with `J`
  have hKJ : K * Matrix.J (Fin n) ℝ = Matrix.J (Fin n) ℝ * K := by
    calc K * Matrix.J (Fin n) ℝ = K * Matrix.J (Fin n) ℝ * (Kᵀ * K) := by rw [h2, Matrix.mul_one]
      _ = (K * Matrix.J (Fin n) ℝ * Kᵀ) * K := by simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin n) ℝ * K := by rw [hsp]
  have hKJ' : Kᵀ * Matrix.J (Fin n) ℝ = Matrix.J (Fin n) ℝ * Kᵀ := by
    calc Kᵀ * Matrix.J (Fin n) ℝ = Kᵀ * (K * Matrix.J (Fin n) ℝ * Kᵀ) := by rw [hsp]
      _ = (Kᵀ * K) * Matrix.J (Fin n) ℝ * Kᵀ := by simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin n) ℝ * Kᵀ := by rw [h2, Matrix.one_mul]
  have hDJ : Matrix.diagonal (Sum.elim d d) * Matrix.J (Fin n) ℝ =
      Matrix.J (Fin n) ℝ * Matrix.diagonal (Sum.elim d d) := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases a with j | j <;> rcases b with k | k <;>
      by_cases h : j = k <;> simp [Matrix.J, h, mul_comm]
  have hSJ : S * Matrix.J (Fin n) ℝ = Matrix.J (Fin n) ℝ * S := by
    rw [hS]
    calc K * Matrix.diagonal (Sum.elim d d) * Kᵀ * Matrix.J (Fin n) ℝ
        = K * Matrix.diagonal (Sum.elim d d) * (Kᵀ * Matrix.J (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = K * (Matrix.diagonal (Sum.elim d d) * Matrix.J (Fin n) ℝ) * Kᵀ := by
          rw [hKJ']
          simp only [Matrix.mul_assoc]
      _ = (K * Matrix.J (Fin n) ℝ) * Matrix.diagonal (Sum.elim d d) * Kᵀ := by
          rw [hDJ]
          simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin n) ℝ * (K * Matrix.diagonal (Sum.elim d d) * Kᵀ) := by
          rw [hKJ]
          simp only [Matrix.mul_assoc]
  -- read off the blocks of `S J = J S`
  refine ⟨fun j k => ?_, fun j k => ?_⟩
  · have h := congrFun (congrFun hSJ (Sum.inl j)) (Sum.inr k)
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply] at h
    exact h
  · have h := congrFun (congrFun hSJ (Sum.inl j)) (Sum.inl k)
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply] at h
    exact h

/-! ### The equivalence -/

theorem solution {n : ℕ} (ρ : State (Occupation (Fin n))) :
    IsPassive ρ ↔
      ∃ (S K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (d : Fin n → ℝ),
        IsGaussianState ρ 0 S ∧ AgnGaussTomo.IsWilliamson S K d ∧
          K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  constructor
  · intro hρ
    obtain ⟨μ, S, hG⟩ := hρ.1
    obtain ⟨hμ, hqq, hqp⟩ := passive_gauge_invariance ρ hρ μ S hG
    subst hμ
    have hpd : S.PosDef := (gaussian_overlap ρ ρ 0 0 S S hG hG).1
    obtain ⟨K, d, hW, hK⟩ := williamson_of_gauge S hpd hqq hqp
    exact ⟨S, K, d, hG, hW, hK⟩
  · rintro ⟨S, K, d, hG, hW, hK⟩
    obtain ⟨hqq, hqp⟩ := gauge_of_williamson S K d hW hK
    exact ⟨⟨0, S, hG⟩, blockDiag_of_gauge ρ S hG hqq hqp⟩
