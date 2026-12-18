-- Prove2me | solution 1 for PrettyGoodCriterion.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:22:02.516766+00:00
-- url     : https://prove2.me/submissions/405dbacd-58b4-49ee-96e2-23f8ff668797

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_77.hex_eb.Def_PrettyGoodCriterion_pgmError
import Definitions.hex_79.hex_57.Def_PrettyGoodCriterion_OutputSymmetric
import Theorems.hex_89.hex_3e.Thm_PrettyGoodCriterion_lemma_10

open scoped ComplexOrder

open PrettyGoodCriterion

namespace L11

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

lemma pow_conj (V D : Matrix n n ℂ) (hV : star V * V = 1) (hV' : V * star V = 1) :
    ∀ k : ℕ, (V * D * star V) ^ k = V * D ^ k * star V := by
  intro k
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one]; exact hV'.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star V) V, hV, Matrix.one_mul]

lemma aeval_conj (V D : Matrix n n ℂ) (hV : star V * V = 1) (hV' : V * star V = 1) (p : ℝ[X]) :
    aeval (V * D * star V) p = V * aeval D p * star V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, pow_conj V D hV hV' k]
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

lemma aeval_diag (μ : n → ℝ) (p : ℝ[X]) :
    aeval (diagonal (fun i => ((μ i : ℝ) : ℂ))) p = diagonal (fun i => ((p.eval (μ i) : ℝ) : ℂ)) := by
  have h1 : diagonal (fun i => ((μ i : ℝ) : ℂ)) = Matrix.diagonalAlgHom ℝ (fun i => ((μ i : ℝ) : ℂ)) := rfl
  rw [h1, aeval_algHom_apply, aeval_pi_apply]
  simp only [Matrix.diagonalAlgHom_apply]
  congr 1
  funext i
  rw [show ((μ i : ℝ) : ℂ) = algebraMap ℝ ℂ (μ i) from rfl, aeval_algebraMap_apply]
  rfl

lemma cfc_spectral (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n n ℂ)
    (hV : star V * V = 1) (hV' : V * star V = 1) (μ : n → ℝ)
    (h : A = V * diagonal (fun i => ((μ i : ℝ) : ℂ)) * star V) (g : ℝ → ℝ) :
    cfc g A = V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ)) * star V := by
  classical
  set s : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image μ with hs
  set p : ℝ[X] := Lagrange.interpolate s id g with hp
  have hpe : ∀ x ∈ s, p.eval x = g x := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node (r := g) (Set.injOn_id _) hx
  have hspec : (spectrum ℝ A).EqOn g (fun x => p.eval x) := by
    intro x hx
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hpe _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
  rw [cfc_congr hspec, cfc_polynomial p A, h, aeval_conj V _ hV hV', aeval_diag]
  have hfun : (fun i => ((p.eval (μ i) : ℝ) : ℂ)) = (fun i => ((g (μ i) : ℝ) : ℂ)) := by
    funext i
    rw [hpe _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  rw [hfun]


lemma herm_spectral (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]; rfl

lemma invSqrt_spec (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n n ℂ)
    (hV : star V * V = 1) (hV' : V * star V = 1) (μ : n → ℝ)
    (h : A = V * diagonal (fun i => ((μ i : ℝ) : ℂ)) * star V) :
    invSqrt A = V * diagonal (fun i => (((Real.sqrt (μ i))⁻¹ : ℝ) : ℂ)) * star V := by
  unfold invSqrt
  exact cfc_spectral A hA V hV hV' μ h _

lemma invSqrt_half (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    invSqrt ((1 / 2 : ℂ) • A) = ((Real.sqrt 2 : ℝ) : ℂ) • invSqrt A := by
  set U := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hV : star U * U = 1 := Unitary.coe_star_mul_self _
  have hV' : U * star U = 1 := Unitary.coe_mul_star_self _
  have h1 := herm_spectral A hA
  have hHalf : ((1 / 2 : ℂ) • A).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hA.eq]
    congr 1
    simp
  have hdiag : diagonal (fun i => ((hA.eigenvalues i / 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) • diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have h2 : (1 / 2 : ℂ) • A = U * diagonal (fun i => ((hA.eigenvalues i / 2 : ℝ) : ℂ)) * star U := by
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← h1]
  rw [invSqrt_spec _ hHalf U hV hV' _ h2, invSqrt_spec A hA U hV hV' _ h1]
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) • (U * diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
      star U) = U * (((Real.sqrt 2 : ℝ) : ℂ) • diagonal (fun i => (((Real.sqrt (hA.eigenvalues i))⁻¹ : ℝ) : ℂ))) *
      star U by rw [Matrix.mul_smul, Matrix.smul_mul]]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    rcases eq_or_ne (Real.sqrt (hA.eigenvalues i)) 0 with h | h
    · rw [h]; simp
    · have h2' : Real.sqrt 2 ≠ 0 := by positivity
      push_cast
      field_simp
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma invSqrt_conj (A : Matrix n n ℂ) (hA : A.IsHermitian) (W : Matrix n n ℂ)
    (hW : star W * W = 1) (hW' : W * star W = 1) :
    invSqrt (W * A * star W) = W * invSqrt A * star W := by
  set U := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hV : star U * U = 1 := Unitary.coe_star_mul_self _
  have hV' : U * star U = 1 := Unitary.coe_mul_star_self _
  have h1 := herm_spectral A hA
  have hWA : (W * A * star W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hWU : star (W * U) * (W * U) = 1 := by
    rw [StarMul.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star W), hW, Matrix.one_mul, hV]
  have hWU' : (W * U) * star (W * U) = 1 := by
    rw [StarMul.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hV', Matrix.one_mul, hW']
  have h2 : W * A * star W = (W * U) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (W * U) := by
    conv_lhs => rw [h1]
    rw [StarMul.star_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [invSqrt_spec _ hWA (W * U) hWU hWU' _ h2, invSqrt_spec A hA U hV hV' _ h1]
  rw [StarMul.star_mul]
  simp only [Matrix.mul_assoc]

lemma invSqrt_blockDiagonal (F : Fin 2 → Matrix n n ℂ) (hF : ∀ f, (F f).IsHermitian) :
    invSqrt (blockDiagonal F) = blockDiagonal (fun f => invSqrt (F f)) := by
  set U : Fin 2 → Matrix n n ℂ := fun f => ((hF f).eigenvectorUnitary : Matrix n n ℂ) with hU
  have hV : ∀ f, star (U f) * U f = 1 := fun f => Unitary.coe_star_mul_self _
  have hV' : ∀ f, U f * star (U f) = 1 := fun f => Unitary.coe_mul_star_self _
  set lam : Fin 2 → n → ℝ := fun f => (hF f).eigenvalues with hlam
  have h1 : ∀ f, F f = U f * diagonal (fun i => ((lam f i : ℝ) : ℂ)) * star (U f) :=
    fun f => herm_spectral (F f) (hF f)
  set V := blockDiagonal U with hVdef
  have hstarV : star V = blockDiagonal (fun f => star (U f)) := by
    rw [hVdef, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose]; rfl
  have hVV : star V * V = 1 := by
    rw [hstarV, hVdef, ← Matrix.blockDiagonal_mul]
    simp only [hV]
    exact Matrix.blockDiagonal_one
  have hVV' : V * star V = 1 := by
    rw [hstarV, hVdef, ← Matrix.blockDiagonal_mul]
    simp only [hV']
    exact Matrix.blockDiagonal_one
  have hBH : (blockDiagonal F).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext f
    exact (hF f).eq
  have h2 : blockDiagonal F = V * diagonal (fun p : n × Fin 2 => ((lam p.2 p.1 : ℝ) : ℂ)) * star V := by
    rw [hstarV, hVdef]
    have : diagonal (fun p : n × Fin 2 => ((lam p.2 p.1 : ℝ) : ℂ)) =
        blockDiagonal (fun f => diagonal (fun i => ((lam f i : ℝ) : ℂ))) := by
      rw [Matrix.blockDiagonal_diagonal]
    rw [this, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext f
    exact h1 f
  rw [invSqrt_spec _ hBH V hVV hVV' _ h2, hstarV, hVdef]
  have : diagonal (fun p : n × Fin 2 => (((Real.sqrt (lam p.2 p.1))⁻¹ : ℝ) : ℂ)) =
      blockDiagonal (fun f => diagonal (fun i => (((Real.sqrt (lam f i))⁻¹ : ℝ) : ℂ))) := by
    rw [Matrix.blockDiagonal_diagonal]
  rw [this, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  funext f
  rw [invSqrt_spec (F f) (hF f) (U f) (hV f) (hV' f) (lam f) (h1 f)]

/-- The partial trace over the flag qubit. -/
noncomputable def ptr2 : Matrix (n × Fin 2) (n × Fin 2) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Matrix.of fun i j => ∑ f : Fin 2, X (i, f) (j, f)
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Fin.sum_univ_two]; ring

lemma ptr2_apply (X : Matrix (n × Fin 2) (n × Fin 2) ℂ) (i j : n) :
    ptr2 X i j = ∑ f : Fin 2, X (i, f) (j, f) := rfl

lemma ptr2_channel : WildeQIT.EntBreaking.IsQuantumChannel (ptr2 (n := n)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro r X hX
    set K : Fin 2 → Matrix (Fin r × n) (Fin r × (n × Fin 2)) ℂ :=
      fun f p q => if p.1 = q.1 ∧ q.2 = (p.2, f) then 1 else 0 with hK
    have hEq : QAlgorithms.idTensorSuperop (ptr2 (n := n)) X = ∑ f, K f * X * (K f).conjTranspose := by
      ext p q
      rw [Matrix.sum_apply]
      simp only [QAlgorithms.idTensorSuperop, Matrix.of_apply, ptr2_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      have h1 : ∀ v, (K f * X) p v = X (p.1, (p.2, f)) v := by
        intro v
        rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, (p.2, f))]
        · simp [hK]
        · intro u _ hu
          simp only [hK]
          rw [if_neg, zero_mul]
          rintro ⟨e1, e2⟩
          exact hu (Prod.ext e1.symm e2)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Matrix.mul_apply, Finset.sum_eq_single (q.1, (q.2, f))]
      · rw [h1, Matrix.conjTranspose_apply]
        simp [hK]
      · intro v _ hv
        rw [Matrix.conjTranspose_apply]
        simp only [hK]
        rw [if_neg, star_zero, mul_zero]
        rintro ⟨e1, e2⟩
        exact hv (Prod.ext e1.symm e2)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq]
    exact Matrix.posSemidef_sum _ (fun f _ => hX.mul_mul_conjTranspose_same (K f))
  · intro X
    unfold Matrix.trace
    simp only [Matrix.diag, ptr2_apply]
    rw [Fintype.sum_prod_type]

lemma sum_erase_fin2 (f : Fin 2 → Fin 2 → ℝ) :
    ∑ x, ∑ xh ∈ Finset.univ.erase x, f x xh = f 0 1 + f 1 0 := by
  rw [Fin.sum_univ_two]
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} from by decide,
    show (Finset.univ.erase (1 : Fin 2)) = {0} from by decide]
  simp

lemma avg_bin (σ : Fin 2 → Matrix n n ℂ) (g : ℝ) :
    HolevoCQ.avgState σ (binPrior g) = ((1 - g : ℝ) : ℂ) • σ 0 + ((g : ℝ) : ℂ) • σ 1 := by
  unfold HolevoCQ.avgState
  rw [Fin.sum_univ_two]
  simp [binPrior]

lemma pgmBitError_eq (σ : Fin 2 → Matrix n n ℂ) (g : ℝ) :
    pgmBitError g σ = (1 - g) * (σ 0 * pgm (binPrior g) σ 1).trace.re +
      g * (σ 1 * pgm (binPrior g) σ 0).trace.re := by
  unfold pgmBitError pgmError
  rw [sum_erase_fin2 (fun x xh => binPrior g x * (σ x * pgm (binPrior g) σ xh).trace.re)]
  simp [binPrior]

end L11

/-- **Lemma 11 (Uniform prior maximizes the PGM bit error rate)**, Alrabiah–Guruswami,
arXiv:2608.09347 (held version), p.18 (PDF 20); proof in Appendix A.6, p.72 (PDF 74).

For an output-symmetric pair of density matrices `σ₀, σ₁` and every `γ ∈ [0, 1]`,
`p_{e,γ}(σ₀, σ₁) ⩽ p_{e,1/2}(σ₀, σ₁) = p_e(σ₀, σ₁)`, where `p_{e,γ}` is the PGM error of
`ℰ_γ = {(1 − γ, σ₀), (γ, σ₁)}`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Fin 2 → Matrix ι ι ℂ)
    (hσ : ∀ b, QAlgorithms.IsDensityMatrix (σ b)) (hsym : OutputSymmetric σ) :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, pgmBitError γ σ ≤ pgmBitError (1 / 2) σ) ∧
      pgmBitError (1 / 2) σ = pgmBitErrorUniform σ := by
  classical
  refine ⟨?_, rfl⟩
  intro γ hγ
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨U, hU, hU0, hU1⟩ := hsym
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  -- the two priors and the flagged ensemble
  set gam : Fin 2 → ℝ := ![γ, 1 - γ] with hgam
  set D : Fin 2 → Fin 2 → ℝ := fun x f => binPrior (gam f) x with hD
  set τ : Fin 2 → Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
    fun x => Matrix.blockDiagonal (fun f => ((D x f : ℝ) : ℂ) • σ x) with hτ
  set p2 : Fin 2 → ℝ := binPrior (1 / 2) with hp2
  set ρ : Fin 2 → Matrix ι ι ℂ := fun f => HolevoCQ.avgState σ (binPrior (gam f)) with hρ
  set R : Fin 2 → Matrix ι ι ℂ := fun f => invSqrt (ρ f) with hR
  have hσH : ∀ b, (σ b).IsHermitian := fun b => (hσ b).1.1
  have hρH : ∀ f, (ρ f).IsHermitian := by
    intro f
    simp only [hρ]
    rw [L11.avg_bin]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, (hσH 0).eq,
      (hσH 1).eq]
    simp
  have hD01 : ∀ x, D x 0 + D x 1 = 1 := by
    intro x; fin_cases x <;> simp [hD, hgam, binPrior] <;> ring
  have hD0 : ∀ x f, 0 ≤ D x f := by
    intro x f; fin_cases x <;> fin_cases f <;> simp [hD, hgam, binPrior] <;> linarith
  -- the average state of the flagged ensemble
  have hK1 : HolevoCQ.avgState τ p2 = Matrix.blockDiagonal (fun f => (1 / 2 : ℂ) • ρ f) := by
    unfold HolevoCQ.avgState
    ext ⟨i, f⟩ ⟨j, f'⟩
    rw [Matrix.sum_apply, Matrix.blockDiagonal_apply']
    simp only [hτ, Matrix.smul_apply, Matrix.blockDiagonal_apply', smul_eq_mul]
    split_ifs with hff
    · subst hff
      simp only [hρ, L11.avg_bin]
      simp only [Fin.sum_univ_two, hp2, hD, hgam, binPrior, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      fin_cases f <;> simp <;> ring
    · simp
  have hK3 : invSqrt (HolevoCQ.avgState τ p2) =
      Matrix.blockDiagonal (fun f => ((Real.sqrt 2 : ℝ) : ℂ) • R f) := by
    rw [hK1, L11.invSqrt_blockDiagonal _ (fun f => by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, (hρH f).eq]; congr 1; simp)]
    congr 1
    funext f
    exact L11.invSqrt_half (ρ f) (hρH f)
  have hK4 : ∀ xh, pgm p2 τ xh = Matrix.blockDiagonal (fun f => pgm (binPrior (gam f)) σ xh) := by
    intro xh
    unfold pgm
    rw [hK3]
    simp only [hτ]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_smul]
    congr 1
    funext f
    rw [Pi.smul_apply]
    show ((p2 xh : ℝ) : ℂ) • ((((Real.sqrt 2 : ℝ) : ℂ) • R f) * (((D xh f : ℝ) : ℂ) • σ xh) *
      (((Real.sqrt 2 : ℝ) : ℂ) • R f)) = ((binPrior (gam f) xh : ℝ) : ℂ) • (R f * σ xh * R f)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hp : ((p2 xh : ℝ) : ℂ) = 1 / 2 := by
      simp only [hp2, binPrior]; fin_cases xh <;> simp <;> norm_num
    have hDD : D xh f = binPrior (gam f) xh := rfl
    rw [hp, hDD]
    linear_combination (((binPrior (gam f) xh : ℝ) : ℂ) / 2) * h2
  -- the error of the flagged ensemble is the average of the two bit errors
  have hK5 : ∀ x xh, (τ x * pgm p2 τ xh).trace =
      ∑ f : Fin 2, ((D x f : ℝ) : ℂ) * (σ x * pgm (binPrior (gam f)) σ xh).trace := by
    intro x xh
    rw [hK4]
    simp only [hτ]
    rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hK6 : pgmError p2 τ = (1 / 2) * (pgmBitError γ σ + pgmBitError (1 - γ) σ) := by
    unfold pgmError
    rw [L11.sum_erase_fin2 (fun x xh => p2 x * (τ x * pgm p2 τ xh).trace.re), hK5, hK5,
      L11.pgmBitError_eq, L11.pgmBitError_eq]
    simp only [Fin.sum_univ_two, Complex.add_re, Complex.re_ofReal_mul, hD, hp2, hgam, binPrior]
    simp
    ring
  -- symmetry
  have hρ1 : HolevoCQ.avgState σ (binPrior (1 - γ)) = U * HolevoCQ.avgState σ (binPrior γ) * star U := by
    rw [L11.avg_bin, L11.avg_bin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, hU0, hU1]
    rw [add_comm]
    congr 2
    norm_num
  have hρ0H : (HolevoCQ.avgState σ (binPrior γ)).IsHermitian := hρH 0
  have hR1 : invSqrt (HolevoCQ.avgState σ (binPrior (1 - γ))) =
      U * invSqrt (HolevoCQ.avgState σ (binPrior γ)) * star U := by
    rw [hρ1, L11.invSqrt_conj _ hρ0H U hUU hUU']
  have htrc : ∀ A B : Matrix ι ι ℂ, (U * A * star U * (U * B * star U)).trace = (A * B).trace := by
    intro A B
    have : U * A * star U * (U * B * star U) = U * (A * B) * star U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
    rw [this, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hK7 : pgmBitError (1 - γ) σ = pgmBitError γ σ := by
    rw [L11.pgmBitError_eq, L11.pgmBitError_eq]
    unfold pgm
    rw [hR1]
    set S := invSqrt (HolevoCQ.avgState σ (binPrior γ)) with hS
    have gen : ∀ A B : Matrix ι ι ℂ, (U * A * star U * ((U * S * star U) * (U * B * star U) *
        (U * S * star U))).trace = (A * (S * B * S)).trace := by
      intro A B
      have : U * A * star U * ((U * S * star U) * (U * B * star U) * (U * S * star U)) =
          U * (A * (S * B * S)) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (star U) U, hUU,
          Matrix.one_mul, ← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
      rw [this, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have k1 : (σ 0 * ((U * S * star U) * σ 1 * (U * S * star U))).trace = (σ 1 * (S * σ 0 * S)).trace := by
      have h : σ 0 * ((U * S * star U) * σ 1 * (U * S * star U)) =
          (U * σ 1 * star U) * ((U * S * star U) * (U * σ 0 * star U) * (U * S * star U)) := by
        rw [hU1, hU0]
      rw [h, gen]
    have k2 : (σ 1 * ((U * S * star U) * σ 0 * (U * S * star U))).trace = (σ 0 * (S * σ 1 * S)).trace := by
      have h : σ 1 * ((U * S * star U) * σ 0 * (U * S * star U)) =
          (U * σ 0 * star U) * ((U * S * star U) * (U * σ 1 * star U) * (U * S * star U)) := by
        rw [hU0, hU1]
      rw [h, gen]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, k1, k2]
    simp only [binPrior]
    simp
    ring
  -- the flagged states are density matrices, and the flag trace returns `σ`
  have hτkron : ∀ x, τ x = Matrix.kroneckerMap (· * ·) (σ x) (Matrix.diagonal (fun f => ((D x f : ℝ) : ℂ))) := by
    intro x
    ext ⟨i, f⟩ ⟨j, f'⟩
    simp only [hτ, Matrix.blockDiagonal_apply', Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hτd : ∀ x, QAlgorithms.IsDensityMatrix (τ x) := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [hτkron x]
      exact (hσ x).1.kronecker (Matrix.PosSemidef.diagonal (fun f => Complex.zero_le_real.mpr (hD0 x f)))
    · simp only [hτ]
      rw [Matrix.trace_blockDiagonal]
      simp only [Matrix.trace_smul, smul_eq_mul, (hσ x).2, mul_one]
      rw [Fin.sum_univ_two, ← Complex.ofReal_add, hD01 x, Complex.ofReal_one]
  have hNτ : (fun x => L11.ptr2 (τ x)) = σ := by
    funext x
    ext i j
    rw [L11.ptr2_apply]
    simp only [hτ, Matrix.blockDiagonal_apply', if_true, Matrix.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_two, ← add_mul, ← Complex.ofReal_add, hD01 x, Complex.ofReal_one, one_mul]
  have hp0 : ∀ x, 0 ≤ p2 x := by intro x; simp only [hp2, binPrior]; fin_cases x <;> simp <;> norm_num
  have hpsum : ∑ x, p2 x = 1 := by
    simp only [hp2, binPrior, Fin.sum_univ_two]
    norm_num
  have h10 := lemma_10 p2 τ hp0 hpsum hτd L11.ptr2 L11.ptr2_channel
  rw [hNτ, hK6, hK7] at h10
  have : pgmError p2 σ = pgmBitError (1 / 2) σ := rfl
  rw [this] at h10
  linarith
