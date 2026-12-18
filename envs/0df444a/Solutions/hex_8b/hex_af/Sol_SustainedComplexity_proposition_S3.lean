-- Prove2me | solution 1 for SustainedComplexity.proposition_S3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:34:48.10662+00:00
-- url     : https://prove2.me/submissions/7b140af3-7efb-4879-aa12-3a3528f586ea

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open SustainedComplexity

section A
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S13_conj_mul (U : Matrix.unitaryGroup ι ℂ) (d e : ι → ℂ) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ)) *
      ((U : Matrix ι ι ℂ) * Matrix.diagonal e * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => d i * e i) * star (U : Matrix ι ι ℂ) := by
  have h : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  calc _ = (U : Matrix ι ι ℂ) * Matrix.diagonal d * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ))
        * Matrix.diagonal e * star (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc (U : Matrix ι ι ℂ), Matrix.diagonal_mul_diagonal]

lemma S13_conj_psd (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ)).PosSemidef := by
  have h1 : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast hd i
  have := h1.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

lemma S13_spec (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma S13_msqrt (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (msqrt A).PosSemidef ∧ msqrt A * msqrt A = A := by
  unfold msqrt
  rw [dif_pos hA.1]
  refine ⟨S13_conj_psd _ _ (fun i => Real.sqrt_nonneg _), ?_⟩
  rw [S13_conj_mul]
  conv_rhs => rw [S13_spec A hA.1]
  congr 2
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]

open scoped MatrixOrder in
lemma S13_unique (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : P * P = Q * Q) : P = Q := by
  have h1 := CFC.sqrt_mul_self P hP.nonneg
  have h2 := CFC.sqrt_mul_self Q hQ.nonneg
  rw [← h1, ← h2, h]

lemma S13_traceNorm_herm (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    ∃ S : Matrix ι ι ℂ, S.IsHermitian ∧ opNorm S ≤ 1 ∧ traceNorm X = ((S * X).trace).re := by
  set U := hX.eigenvectorUnitary with hU
  set l := hX.eigenvalues with hl
  refine ⟨(U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((SignType.sign (l i) : ℝ) : ℂ)) *
      star (U : Matrix ι ι ℂ), ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    congr 1
    funext i; simp
  · unfold opNorm
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    open scoped Matrix.Norms.L2Operator in
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Complex.norm_real]
    rcases lt_trichotomy (l i) 0 with h | h | h
    · simp [sign_neg h]
    · simp [h]
    · simp [sign_pos h]
  · have hXe := S13_spec X hX
    have habs : ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((SignType.sign (l i) : ℝ) : ℂ)) *
      star (U : Matrix ι ι ℂ)) * X = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((|l i| : ℝ) : ℂ)) *
      star (U : Matrix ι ι ℂ) := by
      conv_lhs => rw [hXe]
      rw [S13_conj_mul]
      congr 2
      congr 1
      funext i
      rw [← Complex.ofReal_mul]
      congr 1
      rcases lt_trichotomy (l i) 0 with h | h | h
      · simp [sign_neg h, abs_of_neg h]; rfl
      · simp [h]
      · simp [sign_pos h, abs_of_pos h]; rfl
    rw [habs]
    unfold traceNorm
    have hpsd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    have := S13_msqrt _ hpsd
    have habs2 := S13_conj_psd U (fun i => |l i|) (fun i => abs_nonneg _)
    rw [S13_unique _ _ this.1 habs2]
    rw [this.2, S13_conj_mul, hX.eq]
    conv_lhs => rw [hXe]
    rw [S13_conj_mul]
    congr 2
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
end A

section B
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma S13_restrict_glue (A : Finset S) (a : Config A) (e : Config ↥(Aᶜ : Finset S)) :
    restrict A (glue A a e) = a := by
  funext v; simp [restrict, glue]

lemma S13_glue_agree (A : Finset S) (a a' : Config A) (e e' : Config ↥(Aᶜ : Finset S)) :
    (∀ v, v ∉ A → glue A a e v = glue A a' e' v) ↔ e = e' := by
  constructor
  · intro h
    funext v
    have hv : v.1 ∉ A := Finset.mem_compl.mp v.2
    have := h v.1 hv
    simpa [glue, hv] using this
  · rintro rfl v hv
    simp [glue, hv]

def S13_glueEquiv (A : Finset S) : Config A × Config ↥(Aᶜ : Finset S) ≃ Config S where
  toFun p := glue A p.1 p.2
  invFun x := (restrict A x, fun v => x v.1)
  left_inv p := by
    ext v
    · simp [restrict, glue]
    · have hv : v.1 ∉ A := Finset.mem_compl.mp v.2
      simp [glue, hv]
  right_inv x := by
    funext v
    by_cases hv : v ∈ A <;> simp [glue, restrict, hv]

lemma S13_sum_glue {M : Type*} [AddCommMonoid M] (A : Finset S) (f : Config S → M) :
    ∑ x, f x = ∑ a : Config A, ∑ e : Config ↥(Aᶜ : Finset S), f (glue A a e) := by
  rw [← (S13_glueEquiv A).sum_comp, Fintype.sum_prod_type]
  rfl

lemma S13_trace_ptrace (A : Finset S) (O : Op A) (Y : Op S) :
    (O * ptrace A Y).trace = (embedOp A O * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptrace, embedOp]
  rw [S13_sum_glue A]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S13_sum_glue A]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [S13_restrict_glue, S13_glue_agree]
  simp

lemma S13_expect_embed (A : Finset S) (O : Op A) (v : Vec S) :
    expect v (embedOp A O) =
      ∑ e : Config ↥(Aᶜ : Finset S), expect (fun a => v (glue A a e)) O := by
  simp only [expect, braket, Matrix.mulVec, dotProduct, embedOp]
  rw [S13_sum_glue A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [S13_sum_glue A]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [S13_restrict_glue, S13_glue_agree]
  simp

lemma S13_expect_le {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ)
    (hO : opNorm O ≤ 1) (w : ι → ℂ) : ‖expect w O‖ ≤ ∑ x, ‖w x‖ ^ 2 := by
  have h1 : expect w O = inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (WithLp.toLp 2 w)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp [expect, braket, dotProduct, mul_comm]
  rw [h1]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (WithLp.toLp 2 w))
  have h3 := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O).le_opNorm (WithLp.toLp 2 w)
  have h4 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  unfold opNorm at hO
  have h5 := norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
  nlinarith [mul_le_mul_of_nonneg_right hO h5]

lemma S13_expect_embed_le (A : Finset S) (O : Op A) (hO : opNorm O ≤ 1) (v : Vec S) :
    ‖expect v (embedOp A O)‖ ≤ ∑ x, ‖v x‖ ^ 2 := by
  rw [S13_expect_embed, S13_sum_glue A, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  exact S13_expect_le O hO _

lemma S13_trace_ketbra {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (B * ketbra v).trace = expect v B := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, expect, braket, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma S13_trace_psd_le {ι : Type*} [Fintype ι] [DecidableEq ι] (E ρ : Matrix ι ι ℂ)
    (hE : ∀ v : ι → ℂ, ‖expect v E‖ ≤ ∑ x, ‖v x‖ ^ 2) (hρ : ρ.PosSemidef) :
    ‖(E * ρ).trace‖ ≤ (ρ.trace).re := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix ι ι ℂ, ρ = Bᴴ * B := by
    have h := S13_msqrt ρ hρ
    exact ⟨msqrt ρ, by rw [h.1.1.eq, h.2]⟩
  have h1 : (E * (Bᴴ * B)).trace = ∑ i, expect (fun x => star (B i x)) E := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, expect,
      braket, Matrix.mulVec, dotProduct, Finset.mul_sum, star_star]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ((Bᴴ * B).trace).re = ∑ i, ∑ x, ‖star (B i x)‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  rw [h1, h2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hE _)
end B

section C
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S13_basis (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E) :
    (Matrix.of fun x μ => u μ x) * (Matrix.of fun x μ => u μ x)ᴴ = 1 ∧ H.IsHermitian := by
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have h1 : Wᴴ * W = 1 := by
    ext μ ν
    have := hu.1 μ ν
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hW, Matrix.of_apply, Matrix.one_apply]
    simp only [braket] at this
    rw [this]
    by_cases h : μ = ν <;> simp [h]
  have h2 : W * Wᴴ = 1 := mul_eq_one_comm.mp h1
  have h3 : H * W = W * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) := by
    ext x μ
    have := congrFun (hu.2 μ) x
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hW, Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have h4 : H = W * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) * Wᴴ := by
    rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]
  refine ⟨h2, ?_⟩
  rw [h4, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  congr 1
  funext i; simp

lemma S13_parseval (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : ι → ℂ) : ∑ μ, ‖braket (u μ) ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  obtain ⟨h2, -⟩ := S13_basis H u E hu
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have hb : ∀ μ, braket (u μ) ψ = (Wᴴ *ᵥ ψ) μ := by
    intro μ
    simp [braket, Matrix.mulVec, dotProduct, hW]
  have key : star (Wᴴ *ᵥ ψ) ⬝ᵥ (Wᴴ *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have : ((∑ μ, ‖braket (u μ) ψ‖ ^ 2 : ℝ) : ℂ) = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [dotProduct, Pi.star_apply] at key
    simp only [hb, ← Complex.conj_mul']
    simpa [mul_comm] using key
  exact_mod_cast this

lemma S13_trace_diag (B : Matrix ι ι ℂ) (u : ι → ι → ℂ) (ψ : ι → ℂ) :
    (B * diagState u ψ).trace = ∑ μ, ((‖braket (u μ) ψ‖ ^ 2 : ℝ) : ℂ) * expect (u μ) B := by
  unfold diagState
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, S13_trace_ketbra, smul_eq_mul]

lemma S13_diag_herm (u : ι → ι → ℂ) (ψ : ι → ℂ) : (diagState u ψ).IsHermitian := by
  unfold diagState
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.conjTranspose_smul]
  congr 1
  · simp
  · ext x y; simp [ketbra, mul_comm]
end C

lemma S13_ptrace_herm {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S) (Y : Op S)
    (hY : Y.IsHermitian) : (ptrace A Y).IsHermitian := by
  ext a a'
  simp only [Matrix.conjTranspose_apply, ptrace, star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact hY.apply _ _


section D
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S15_traceNorm_sq (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm X ^ 2 ≤ (Fintype.card ι : ℝ) * ((Xᴴ * X).trace).re := by
  set U := hX.eigenvectorUnitary with hU
  set l := hX.eigenvalues with hl
  have hXe := S13_spec X hX
  have hUU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have htr : ∀ d : ι → ℂ, ((U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ)).trace
      = ∑ i, d i := by
    intro d
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have h1 : traceNorm X = ∑ i, |l i| := by
    unfold traceNorm
    have hpsd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    have := S13_msqrt _ hpsd
    have habs2 := S13_conj_psd U (fun i => |l i|) (fun i => abs_nonneg _)
    rw [S13_unique _ _ this.1 habs2, htr, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [this.2, S13_conj_mul, hX.eq]
    conv_lhs => rw [hXe]
    rw [S13_conj_mul]
    congr 2
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
  have h2 : ((Xᴴ * X).trace).re = ∑ i, l i ^ 2 := by
    rw [hX.eq]
    conv_lhs => rw [hXe]
    rw [S13_conj_mul, htr]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
  rw [h1, h2]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => |l i|)
  simpa [Finset.card_univ] using this
end D


section E
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S9_rep (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E) :
    H = (Matrix.of fun x μ => u μ x) * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) *
      (Matrix.of fun x μ => u μ x)ᴴ := by
  obtain ⟨h2, -⟩ := S13_basis H u E hu
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have h3 : H * W = W * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) := by
    ext x μ
    have := congrFun (hu.2 μ) x
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hW, Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma S9_evolve (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E)
    (t : ℝ) (ψ : ι → ℂ) :
    evolveVec H t ψ = fun x => ∑ μ, Complex.exp (-((t : ℂ) * Complex.I) * (E μ : ℂ)) *
      braket (u μ) ψ * u μ x := by
  obtain ⟨h2, -⟩ := S13_basis H u E hu
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have hrep := S9_rep H u E hu
  rw [← hW] at hrep
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv h2
  have hunit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (Matrix.isUnit_det_of_right_inverse h2)
  have hs : (-((t : ℂ) * Complex.I)) • H =
      W * Matrix.diagonal (fun μ => -((t : ℂ) * Complex.I) * ((E μ : ℝ) : ℂ)) * W⁻¹ := by
    rw [hrep, hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hexp : evolution H t = W * Matrix.diagonal (fun μ => Complex.exp (-((t : ℂ) * Complex.I) * ((E μ : ℝ) : ℂ))) * Wᴴ := by
    unfold evolution
    rw [hs, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
    congr 2
    funext μ
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  unfold evolveVec
  rw [hexp]
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, hW, Matrix.of_apply,
    Matrix.conjTranspose_apply, braket, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro y _
  ring

end E


section P3
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

def wv (u : ι → ι → ℂ) (m x : Fin k → ι) : ℂ := ∏ i, u (m i) (x i)
def cc (c : ι → ℂ) (m : Fin k → ι) : ℂ := ∏ i, c (m i)
def Es (E : ι → ℝ) (m : Fin k → ι) : ℝ := ∑ i, E (m i)

lemma tp_ketbra (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : ι → ℂ) (t : ℝ) (x y : Fin k → ι) :
    tensorPow (ketbra (evolveVec H t ψ)) k x y =
      ∑ m : Fin k → ι, ∑ n : Fin k → ι, (cc (fun μ => braket (u μ) ψ) m * wv u m x *
        star (cc (fun μ => braket (u μ) ψ) n * wv u n y)) *
        Complex.exp (-((t : ℂ) * Complex.I) * ((Es E m - Es E n : ℝ) : ℂ)) := by
  unfold tensorPow ketbra
  rw [S9_evolve H u E hu t ψ]
  rw [Finset.prod_mul_distrib, ← star_prod]
  simp only [Finset.prod_univ_sum, star_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro n _
  unfold cc wv Es
  have h1 : ∀ (j w : Fin k → ι), ∏ i, Complex.exp (-((t : ℂ) * Complex.I) * ((E (j i) : ℝ) : ℂ)) *
      braket (u (j i)) ψ * u (j i) (w i) =
      Complex.exp (-((t : ℂ) * Complex.I) * ((∑ i, E (j i) : ℝ) : ℂ)) *
        ((∏ i, braket (u (j i)) ψ) * ∏ i, u (j i) (w i)) := by
    intro j w
    rw [show (∏ i, Complex.exp (-((t : ℂ) * Complex.I) * ((E (j i) : ℝ) : ℂ)) *
      braket (u (j i)) ψ * u (j i) (w i)) = ∏ i, (Complex.exp (-((t : ℂ) * Complex.I) * ((E (j i) : ℝ) : ℂ)) *
      (braket (u (j i)) ψ * u (j i) (w i))) by
        apply Finset.prod_congr rfl; intro i _; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    push_cast; rw [Finset.mul_sum]
  rw [h1 m x, h1 n y, star_mul]
  rw [show star (Complex.exp (-((t : ℂ) * Complex.I) * ((∑ i, E (n i) : ℝ) : ℂ))) =
    Complex.exp ((t : ℂ) * Complex.I * ((∑ i, E (n i) : ℝ) : ℂ)) by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]]
  have hexp : Complex.exp (-((t : ℂ) * Complex.I) * ((∑ i, E (m i) : ℝ) : ℂ)) *
      Complex.exp ((t : ℂ) * Complex.I * ((∑ i, E (n i) : ℝ) : ℂ)) =
      Complex.exp (-((t : ℂ) * Complex.I) * ((∑ i, E (m i) - ∑ i, E (n i) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]
  ring


open Filter Topology in
lemma avg_exp (Ω : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))) / (T : ℂ))
      atTop (𝓝 (if Ω = 0 then 1 else 0)) := by
  split_ifs with hΩ
  · subst hΩ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by linarith)
    simp [hT0]
  · have hc : (-(Complex.I * (Ω : ℂ))) ≠ 0 := by simp [hΩ, Complex.I_ne_zero]
    have hint : ∀ T : ℝ, ∫ t in (0:ℝ)..T, Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ)) =
        (Complex.exp (-(Complex.I * (Ω : ℂ)) * T) - Complex.exp (-(Complex.I * (Ω : ℂ)) * ((0:ℝ) : ℂ))) /
          (-(Complex.I * (Ω : ℂ))) := by
      intro T
      rw [← integral_exp_mul_complex hc]
      congr 1; funext t; congr 1; ring
    have hbound : ∀ T : ℝ, 0 < T → ‖(∫ t in (0:ℝ)..T, Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))) / (T : ℂ)‖
        ≤ 2 / |Ω| / T := by
      intro T hT
      rw [hint T, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
      have h1 : ‖Complex.exp (-(Complex.I * (Ω : ℂ)) * T) - Complex.exp (-(Complex.I * (Ω : ℂ)) * ((0:ℝ) : ℂ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have e1 : ‖Complex.exp (-(Complex.I * (Ω : ℂ)) * T)‖ = 1 := by
          rw [show -(Complex.I * (Ω : ℂ)) * T = ((-(Ω * T) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [e1]; simp; norm_num
      have h2 : ‖-(Complex.I * (Ω : ℂ))‖ = |Ω| := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [h2]
      have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
      apply div_le_div_of_nonneg_right _ hT.le
      exact div_le_div_of_nonneg_right h1 hΩpos.le
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg _))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      exact hbound T hT
    · exact tendsto_const_nhds.div_atTop tendsto_id


noncomputable def aa (u : ι → ι → ℂ) (ψ : ι → ℂ) (m n x y : Fin k → ι) : ℂ :=
  cc (fun μ => braket (u μ) ψ) m * wv u m x * star (cc (fun μ => braket (u μ) ψ) n * wv u n y)

open Filter Topology in
lemma avg_tp (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : ι → ℂ) (x y : Fin k → ι) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, tensorPow (ketbra (evolveVec H t ψ)) k x y) / (T : ℂ))
      atTop (𝓝 (∑ m : Fin k → ι, ∑ n : Fin k → ι, aa u ψ m n x y *
        (if Es E m - Es E n = 0 then 1 else 0))) := by
  have hfun : (fun T : ℝ => (∫ t in (0 : ℝ)..T, tensorPow (ketbra (evolveVec H t ψ)) k x y) / (T : ℂ)) =
      fun T : ℝ => ∑ m : Fin k → ι, ∑ n : Fin k → ι, aa u ψ m n x y *
        ((∫ t in (0:ℝ)..T, Complex.exp (-((t : ℂ) * Complex.I) * ((Es E m - Es E n : ℝ) : ℂ))) / (T : ℂ)) := by
    funext T
    simp only [tp_ketbra H u E hu ψ]
    rw [intervalIntegral.integral_finset_sum (fun m _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    rw [intervalIntegral.integral_finset_sum (fun n _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro n _
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    rfl
  rw [hfun]
  apply tendsto_finset_sum; intro m _
  apply tendsto_finset_sum; intro n _
  exact (avg_exp _).const_mul _


def Pm (p : ι → ℝ) (m : Fin k → ι) : ℝ := ∏ i, p (m i)

def stab (m : Fin k → ι) : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => m ∘ π = m)).card

lemma tp_diag (u : ι → ι → ℂ) (ψ : ι → ℂ) (x y : Fin k → ι) :
    tensorPow (diagState u ψ) k x y =
      ∑ m : Fin k → ι, ((Pm (fun μ => ‖braket (u μ) ψ‖ ^ 2) m : ℝ) : ℂ) * wv u m x * star (wv u m y) := by
  unfold tensorPow
  have hd : ∀ a b, diagState u ψ a b = ∑ μ, ((‖braket (u μ) ψ‖ ^ 2 : ℝ) : ℂ) * (u μ a * star (u μ b)) := by
    intro a b
    unfold diagState
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro μ _
    rw [Matrix.smul_apply, smul_eq_mul]; rfl
  simp only [hd]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl; intro m _
  unfold Pm wv
  rw [star_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  ring

lemma mul_perm_apply (A : Matrix (Fin k → ι) (Fin k → ι) ℂ) (x y : Fin k → ι) :
    (A * ∑ π : Equiv.Perm (Fin k), permOp (ι := ι) k π) x y = ∑ π : Equiv.Perm (Fin k), A x (y ∘ π) := by
  rw [Matrix.mul_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro π _
  rw [Matrix.mul_apply]
  unfold permOp
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma wv_comp (u : ι → ι → ℂ) (m y : Fin k → ι) (π : Equiv.Perm (Fin k)) :
    wv u m (y ∘ π) = wv u (m ∘ π.symm) y := by
  unfold wv
  rw [← Equiv.prod_comp π (fun j => u ((m ∘ π.symm) j) (y j))]
  apply Finset.prod_congr rfl; intro i _
  simp

lemma Pm_comp (p : ι → ℝ) (m : Fin k → ι) (ρ : Equiv.Perm (Fin k)) : Pm p (m ∘ ρ) = Pm p m := by
  unfold Pm; exact Equiv.prod_comp ρ (fun i => p (m i))

lemma cc_comp (c : ι → ℂ) (m : Fin k → ι) (ρ : Equiv.Perm (Fin k)) : cc c (m ∘ ρ) = cc c m := by
  unfold cc; exact Equiv.prod_comp ρ (fun i => c (m i))

lemma card_fiber (m : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => m ∘ π = m ∘ σ)).card = stab m := by
  unfold stab
  apply Finset.card_nbij' (fun π => π * σ⁻¹) (fun τ => τ * σ)
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    funext i
    have := congrFun hπ (σ⁻¹ i)
    simpa [Equiv.Perm.mul_apply] using this
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ ⊢
    funext i
    have := congrFun hτ (σ i)
    simpa [Equiv.Perm.mul_apply] using this
  · intro π _; simp
  · intro τ _; simp

lemma stab_comp (m : Fin k → ι) (ρ : Equiv.Perm (Fin k)) : stab (m ∘ ρ) = stab m := by
  rw [← card_fiber m ρ]
  unfold stab
  apply Finset.card_nbij' (fun τ => ρ * τ) (fun π => ρ⁻¹ * π)
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ ⊢
    funext i
    have := congrFun hτ i
    simpa [Equiv.Perm.mul_apply] using this
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    funext i
    have := congrFun hπ i
    simpa [Equiv.Perm.mul_apply] using this
  · intro τ _; simp
  · intro π _; simp

lemma stab_pos (m : Fin k → ι) : 0 < stab m := by
  unfold stab
  apply Finset.card_pos.mpr
  exact ⟨1, by simp⟩

lemma count (m : Fin k → ι) (g : (Fin k → ι) → ℂ) :
    ∑ π : Equiv.Perm (Fin k), g (m ∘ π) =
      (stab m : ℂ) * ∑ n : Fin k → ι, (if ∃ σ : Equiv.Perm (Fin k), n = m ∘ σ then g n else 0) := by
  have h1 : ∀ π : Equiv.Perm (Fin k), g (m ∘ π) = ∑ n : Fin k → ι, (if m ∘ π = n then g n else 0) := by
    intro π; rw [Finset.sum_ite_eq]; simp
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hn
  · obtain ⟨σ, rfl⟩ := hn
    rw [card_fiber m σ]
  · have : Finset.filter (fun x : Equiv.Perm (Fin k) => m ∘ x = n) Finset.univ = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hn ⟨π, h.symm⟩
    rw [this]; simp


noncomputable def Wv (u : ι → ι → ℂ) (m x : Fin k → ι) : ℂ :=
  ∑ ρ : Equiv.Perm (Fin k), wv u (m ∘ ρ) x

lemma sum_comp_perm {M : Type*} [AddCommMonoid M] (F : (Fin k → ι) → M) (ρ : Equiv.Perm (Fin k)) :
    ∑ m : Fin k → ι, F (m ∘ ρ) = ∑ m : Fin k → ι, F m := by
  apply Fintype.sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl ι))
  intro m; congr 1

lemma symmetrize (b : (Fin k → ι) → ℂ) (hb : ∀ (m : Fin k → ι) (ρ : Equiv.Perm (Fin k)), b (m ∘ ρ) = b m) (u : ι → ι → ℂ) (x y : Fin k → ι) :
    ∑ m : Fin k → ι, b m * wv u m x * (∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y)) =
      ((k.factorial : ℂ))⁻¹ * ∑ m : Fin k → ι, b m * Wv u m x * star (Wv u m y) := by
  set G : (Fin k → ι) → ℂ := fun m => ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) with hG
  have hGinv : ∀ (m : Fin k → ι) (ρ : Equiv.Perm (Fin k)), G (m ∘ ρ) = G m := by
    intro m ρ
    show ∑ π : Equiv.Perm (Fin k), star (wv u ((m ∘ ρ) ∘ π) y) =
      ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y)
    have : ∀ π : Equiv.Perm (Fin k), (m ∘ ρ) ∘ π = m ∘ ⇑(ρ * π : Equiv.Perm (Fin k)) := fun π => rfl
    simp only [this]
    exact Equiv.sum_comp (Equiv.mulLeft ρ) (fun π : Equiv.Perm (Fin k) => star (wv u (m ∘ ⇑π) y))
  have hk : ((k.factorial : ℂ)) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have hcard : (Fintype.card (Equiv.Perm (Fin k)) : ℂ) = (k.factorial : ℂ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have key : (k.factorial : ℂ) * ∑ m : Fin k → ι, b m * wv u m x * G m =
      ∑ m : Fin k → ι, b m * Wv u m x * star (Wv u m y) := by
    rw [← hcard, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    have h1 : ∀ ρ : Equiv.Perm (Fin k), ∑ m : Fin k → ι, b m * wv u m x * G m =
        ∑ m : Fin k → ι, b m * wv u (m ∘ ρ) x * G m := by
      intro ρ
      rw [← sum_comp_perm (fun m => b m * wv u m x * G m) ρ]
      apply Finset.sum_congr rfl; intro m _
      rw [hb, hGinv]
    rw [Finset.sum_congr rfl (fun ρ _ => h1 ρ), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    unfold Wv
    rw [star_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← key, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

end P3


section Final
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

lemma cc_star (c : ι → ℂ) (m : Fin k → ι) :
    cc c m * star (cc c m) = ((Pm (fun μ => ‖c μ‖ ^ 2) m : ℝ) : ℂ) := by
  unfold cc Pm
  rw [star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  apply Finset.prod_congr rfl; intro i _
  rw [Complex.star_def, Complex.mul_conj']; push_cast; ring

lemma M_entry (u : ι → ι → ℂ) (E : ι → ℝ) (hres : NoResonance k E) (ψ : ι → ℂ) (x y : Fin k → ι) :
    ∑ m : Fin k → ι, ∑ n : Fin k → ι, aa u ψ m n x y * (if Es E m - Es E n = 0 then 1 else 0) =
      ∑ m : Fin k → ι, ((Pm (fun μ => ‖braket (u μ) ψ‖ ^ 2) m / (stab m : ℝ) : ℝ) : ℂ) * wv u m x *
        ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) := by
  apply Finset.sum_congr rfl; intro m _
  have hterm : ∀ n : Fin k → ι, aa u ψ m n x y * (if Es E m - Es E n = 0 then 1 else 0) =
      ((Pm (fun μ => ‖braket (u μ) ψ‖ ^ 2) m : ℝ) : ℂ) * wv u m x *
        (if ∃ σ : Equiv.Perm (Fin k), n = m ∘ σ then star (wv u n y) else 0) := by
    intro n
    by_cases hn : ∃ σ : Equiv.Perm (Fin k), n = m ∘ σ
    · have hE : Es E m - Es E n = 0 := by
        have := (hres m n).mpr hn
        unfold Es; linarith
      rw [if_pos hE, if_pos hn, mul_one]
      obtain ⟨σ, rfl⟩ := hn
      unfold aa
      rw [cc_comp, star_mul, ← cc_star]
      ring
    · have hE : ¬ (Es E m - Es E n = 0) := by
        intro h
        apply hn
        exact (hres m n).mp (by unfold Es at h; linarith)
      rw [if_neg hE, if_neg hn]; simp
  simp only [hterm]
  rw [← Finset.mul_sum]
  have hc := count m (fun n => star (wv u n y))
  have hs : (stab m : ℂ) ≠ 0 := by exact_mod_cast (stab_pos m).ne'
  have : ∑ n : Fin k → ι, (if ∃ σ : Equiv.Perm (Fin k), n = m ∘ σ then star (wv u n y) else 0) =
      ((stab m : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) := by
    rw [hc, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [this]
  push_cast
  ring

lemma rho_entry (u : ι → ι → ℂ) (ψ : ι → ℂ) (x y : Fin k → ι) :
    ∑ π : Equiv.Perm (Fin k), tensorPow (diagState u ψ) k x (y ∘ π) =
      ∑ m : Fin k → ι, ((Pm (fun μ => ‖braket (u μ) ψ‖ ^ 2) m : ℝ) : ℂ) * wv u m x *
        ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) := by
  simp only [tp_diag, wv_comp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k)))
  intro π
  simp [Equiv.Perm.inv_def]

end Final

open Filter Topology in
theorem solution {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (k : ℕ) (hk : 0 < k)
    (hres : NoResonance k E) (ψ : Vec S) (hψ : IsUnitVec ψ) :
    ∃ M : Matrix (Fin k → Config S) (Fin k → Config S) ℂ,
      (∀ x y, Tendsto (fun T : ℝ =>
          (∫ t in (0 : ℝ)..T, tensorPow (ketbra (evolveVec H t ψ)) k x y) / (T : ℂ))
        atTop (nhds (M x y))) ∧
      (tensorPow (diagState u ψ) k * ∑ π : Equiv.Perm (Fin k), permOp k π - M).PosSemidef := by
  set p : Config S → ℝ := fun μ => ‖braket (u μ) ψ‖ ^ 2 with hp
  let M : Matrix (Fin k → Config S) (Fin k → Config S) ℂ := fun x y =>
    ∑ m : Fin k → Config S, ∑ n : Fin k → Config S, aa u ψ m n x y * (if Es E m - Es E n = 0 then 1 else 0)
  refine ⟨M, fun x y => avg_tp H u E hu ψ x y, ?_⟩
  set coef : (Fin k → Config S) → ℝ := fun m => Pm p m * (1 - 1 / (stab m : ℝ)) / (k.factorial : ℝ)
    with hcoef
  have hid : tensorPow (diagState u ψ) k * ∑ π : Equiv.Perm (Fin k), permOp k π - M =
      ∑ m : Fin k → Config S, coef m • Matrix.vecMulVec (Wv u m) (star (Wv u m)) := by
    ext x y
    rw [Matrix.sub_apply, mul_perm_apply, Matrix.sum_apply, rho_entry]
    have hM : M x y = ∑ m : Fin k → Config S, ((Pm p m / (stab m : ℝ) : ℝ) : ℂ) * wv u m x *
        ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) := M_entry u E hres ψ x y
    rw [hM, ← Finset.sum_sub_distrib]
    have hb : ∀ (m : Fin k → Config S) (ρ : Equiv.Perm (Fin k)),
        (fun m => ((Pm p m * (1 - 1 / (stab m : ℝ)) : ℝ) : ℂ)) (m ∘ ρ) =
          (fun m => ((Pm p m * (1 - 1 / (stab m : ℝ)) : ℝ) : ℂ)) m := by
      intro m ρ; simp only [Pm_comp, stab_comp]
    have hsym := symmetrize (fun m => ((Pm p m * (1 - 1 / (stab m : ℝ)) : ℝ) : ℂ)) hb u x y
    have hL : ∑ m : Fin k → Config S, (((Pm p m : ℝ) : ℂ) * wv u m x *
        ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) -
        ((Pm p m / (stab m : ℝ) : ℝ) : ℂ) * wv u m x * ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y)) =
        ∑ m : Fin k → Config S, ((Pm p m * (1 - 1 / (stab m : ℝ)) : ℝ) : ℂ) * wv u m x *
          ∑ π : Equiv.Perm (Fin k), star (wv u (m ∘ π) y) := by
      apply Finset.sum_congr rfl; intro m _
      push_cast; ring
    rw [hL, hsym, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [hcoef]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hid]
  apply Matrix.posSemidef_sum
  intro m _
  apply (Matrix.posSemidef_vecMulVec_self_star (Wv u m)).smul
  rw [hcoef]
  have hP : 0 ≤ Pm p m := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  have hs : (1:ℝ) ≤ stab m := by exact_mod_cast stab_pos m
  have h1 : 0 ≤ 1 - 1 / (stab m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hs
  positivity
