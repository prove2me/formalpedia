-- Prove2me | solution 1 for MildHamilton.Main.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:59.890393+00:00
-- url     : https://prove2.me/submissions/52a84ab4-7a02-46a4-8618-d0f4e5b48266

import Mathlib
import Definitions.hex_b2.hex_b5.Def_TroppMatrixConcentration_spectral
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Theorems.hex_55.hex_9b.Thm_TroppMatrixConcentration_hermitian_bernstein

section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix WithLp

namespace MHx_L24

/-- Complexification of a real matrix. -/
noncomputable def cplx {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℂ :=
  M.map (fun x => (x : ℂ))

lemma norm_cplx_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℝ) (z : EuclideanSpace ℂ n) :
    ‖(EuclideanSpace.equiv m ℂ).symm (cplx F *ᵥ z)‖ ^ 2 ≤ (‖F‖ * ‖z‖) ^ 2 := by
  set x : EuclideanSpace ℝ n := toLp 2 (fun b => (z b).re)
  set y : EuclideanSpace ℝ n := toLp 2 (fun b => (z b).im)
  have hx := F.l2_opNorm_mulVec x
  have hy := F.l2_opNorm_mulVec y
  have hx2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [EuclideanSpace.real_norm_sq_eq] at hx2 hy2
  have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [x, y]; ring
  have hL : ‖(EuclideanSpace.equiv m ℂ).symm (cplx F *ᵥ z)‖ ^ 2 =
      ∑ a, ((F *ᵥ x) a) ^ 2 + ∑ a, ((F *ᵥ y) a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [show ((EuclideanSpace.equiv m ℂ).symm (cplx F *ᵥ z)) a = ∑ b, (F a b : ℂ) * z b from rfl]
    simp [x, y, mulVec, dotProduct, Complex.re_sum, Complex.im_sum]; ring
  simp only [EuclideanSpace.equiv] at hx2 hy2
  rw [hL, mul_pow, hz]
  have e1 : ∑ a, ((F *ᵥ x) a) ^ 2 ≤ ‖F‖ ^ 2 * ‖x‖ ^ 2 := by
    simpa [mul_pow] using hx2
  have e2 : ∑ a, ((F *ᵥ y) a) ^ 2 ≤ ‖F‖ ^ 2 * ‖y‖ ^ 2 := by
    simpa [mul_pow] using hy2
  nlinarith

lemma norm_cplx_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℝ) : ‖cplx F‖ ≤ ‖F‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have h : ‖(toEuclideanLin (cplx F)) z‖ ^ 2 ≤ (‖F‖ * ‖z‖) ^ 2 := norm_cplx_sq_le F z
  have h0 : 0 ≤ ‖F‖ * ‖z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp (by simpa using h)


lemma eig_le_lambdaMax {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (i : n) : hA.eigenvalues i ≤ TroppMatrixConcentration.lambdaMax A :=
  le_csSup A.finite_real_spectrum.bddAbove (hA.eigenvalues_mem_spectrum_real i)

lemma eig_le_norm {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (i : n) : hA.eigenvalues i ≤ ‖A‖ := by
  have hb := A.l2_opNorm_mulVec (hA.eigenvectorBasis i)
  rw [hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, norm_smul] at hb
  have h1 : ‖(EuclideanSpace.equiv n ℂ).symm ⇑(hA.eigenvectorBasis i)‖ = 1 := by
    simpa [EuclideanSpace.equiv] using hA.eigenvectorBasis.norm_eq_one i
  rw [h1, hA.eigenvectorBasis.norm_eq_one i] at hb
  have : |hA.eigenvalues i| ≤ ‖A‖ := by simpa using hb
  linarith [le_abs_self (hA.eigenvalues i)]

lemma lambdaMax_le_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : TroppMatrixConcentration.lambdaMax A ≤ ‖A‖ := by
  unfold TroppMatrixConcentration.lambdaMax
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact eig_le_norm hA i)

lemma psd_shift {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (algebraMap ℂ (Matrix n n ℂ) (TroppMatrixConcentration.lambdaMax A : ℂ) - A).PosSemidef := by
  rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
  refine ⟨?_, ?_⟩
  · refine IsHermitian.sub ?_ hA
    rw [Matrix.algebraMap_eq_diagonal]
    exact isHermitian_diagonal_of_self_adjoint _ (by
      simp [IsSelfAdjoint, Pi.star_def, Complex.conj_ofReal]; rfl)
  · rw [← spectrum.singleton_sub_eq, hA.spectrum_eq_image_range]
    rintro _ ⟨_, rfl, _, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    have := eig_le_lambdaMax hA i
    show (0 : ℂ) ≤ ((TroppMatrixConcentration.lambdaMax A : ℝ) : ℂ) - ((hA.eigenvalues i : ℝ) : ℂ)
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by linarith)

lemma rayleigh_real {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (hM : (cplx M).IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ TroppMatrixConcentration.lambdaMax (cplx M) * (x ⬝ᵥ x) := by
  have h := (psd_shift hM).dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  set L := TroppMatrixConcentration.lambdaMax (cplx M)
  have key : star (fun i => (x i : ℂ)) ⬝ᵥ
      ((algebraMap ℂ (Matrix n n ℂ) (L : ℂ) - cplx M) *ᵥ fun i => (x i : ℂ)) =
      ((L * (x ⬝ᵥ x) - x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
    simp only [sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec, dotProduct_smul]
    simp [dotProduct, mulVec, cplx, Finset.mul_sum, Pi.star_apply]
  rw [key] at h
  have := Complex.zero_le_real.mp h
  linarith

end MHx_L24

end

section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace MHx_L24

lemma norm_transpose_real {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ) : ‖Fᵀ‖ = ‖F‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact l2_opNorm_conjTranspose F

lemma norm_vecMulVec_le {n : Type*} [Fintype n] [DecidableEq n] (f : n → ℝ) :
    ‖vecMulVec f f‖ ≤ ∑ a, f a ^ 2 := by
  set A : Matrix n Unit ℝ := replicateCol Unit f
  have hP : vecMulVec f f = A * Aᴴ := by
    ext a b; simp [A, vecMulVec, mul_apply, replicateCol]
  have hAA : Aᴴ * A = diagonal (fun _ => ∑ a, f a ^ 2) := by
    ext u v; simp [A, mul_apply, replicateCol, diagonal, sq]
  have h1 : ‖A‖ * ‖A‖ = ∑ a, f a ^ 2 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hAA, l2_opNorm_diagonal, pi_norm_const]
    exact Real.norm_of_nonneg (by positivity)
  rw [hP]
  calc ‖A * Aᴴ‖ ≤ ‖A‖ * ‖Aᴴ‖ := l2_opNorm_mul _ _
    _ = _ := by rw [l2_opNorm_conjTranspose, h1]

lemma norm_FDFt_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ) (d : n → ℝ) (B : ℝ) (hd : ∀ j, |d j| ≤ B) (hB : 0 ≤ B) :
    ‖F * diagonal d * Fᵀ‖ ≤ B * ‖F‖ ^ 2 := by
  have hD : ‖(diagonal d : Matrix n n ℝ)‖ ≤ B := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hB).mpr fun j => by simpa using hd j
  calc ‖F * diagonal d * Fᵀ‖ ≤ ‖F * diagonal d‖ * ‖Fᵀ‖ := l2_opNorm_mul _ _
    _ ≤ (‖F‖ * ‖(diagonal d : Matrix n n ℝ)‖) * ‖Fᵀ‖ := by
        gcongr; exact l2_opNorm_mul _ _
    _ ≤ (‖F‖ * B) * ‖F‖ := by rw [norm_transpose_real]; gcongr
    _ = B * ‖F‖ ^ 2 := by ring

/-- The rank-one matrix `f_j f_jᵀ` of the `j`-th column. -/
noncomputable def colP {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (j : Fin s) :
    Matrix (Fin r) (Fin r) ℝ :=
  vecMulVec (fun a => F a j) (fun a => F a j)

lemma sum_sq_colP {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (w : ℝ) :
    ∑ j, w • (colP F j * colP F j) = F * diagonal (fun j => w * ∑ a, F a j ^ 2) * Fᵀ := by
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, transpose_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, mul_apply, colP, vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma quad_colP {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (g : Fin s → ℝ) (x : Fin r → ℝ) :
    x ⬝ᵥ ((∑ j, g j • colP F j) *ᵥ x) = ∑ j, g j * (∑ a, F a j * x a) ^ 2 := by
  simp only [dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply, colP, vecMulVec_apply,
    smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cplx_sum {n : Type*} {ι : Type*} (S : Finset ι) (M : ι → Matrix n n ℝ) :
    cplx (∑ i ∈ S, M i) = ∑ i ∈ S, cplx (M i) := by
  ext a b; simp [cplx, Matrix.sum_apply]

lemma cplx_smul {n : Type*} (w : ℝ) (M : Matrix n n ℝ) :
    cplx (w • M) = (w : ℂ) • cplx M := by
  ext a b; simp [cplx]

lemma cplx_mul {n : Type*} [Fintype n] (M N : Matrix n n ℝ) :
    cplx (M * N) = cplx M * cplx N := by
  ext a b; simp [cplx, mul_apply]

lemma cplx_herm {n : Type*} (M : Matrix n n ℝ) (h : Mᵀ = M) : (cplx M).IsHermitian := by
  ext a b
  have := congrFun (congrFun h a) b
  simp only [transpose_apply] at this
  simp [cplx, conjTranspose_apply, this]

lemma colP_symm {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (j : Fin s) : (colP F j)ᵀ = colP F j := by
  ext a b; simp [colP, vecMulVec_apply, mul_comm]

end MHx_L24

end

section

namespace MHx_L24

/-- Binomial term. -/
noncomputable def bterm (s : ℕ) (q : ℝ) (i : ℕ) : ℝ := (s.choose i : ℝ) * q ^ i * (1 - q) ^ (s - i)

lemma bterm_nonneg (s : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : ℕ) : 0 ≤ bterm s q i := by
  unfold bterm
  have : 0 ≤ 1 - q := by linarith
  positivity

lemma bterm_succ (s : ℕ) (q : ℝ) {i : ℕ} (hi : i < s) :
    bterm s q (i + 1) * (i + 1) * (1 - q) = bterm s q i * (s - i) * q := by
  unfold bterm
  have hc : ((s.choose (i + 1) : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) = (s.choose i : ℝ) * ((s - i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq s i
  have hsi : s - i = (s - (i + 1)) + 1 := by omega
  rw [hsi, pow_succ, pow_succ]
  push_cast [Nat.cast_sub hi.le] at hc ⊢
  linear_combination (q ^ i * q * (1 - q) ^ (s - (i + 1)) * (1 - q)) * hc

lemma bterm_sum (s : ℕ) (q : ℝ) : ∑ i ∈ Finset.range (s + 1), bterm s q i = 1 := by
  have := (add_pow q (1 - q) s).symm
  rw [show q + (1 - q) = 1 by ring, one_pow] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bterm; ring

lemma bterm_mode {s k : ℕ} (hk0 : 0 < k) (hks : k < s) (i : ℕ) (hi : i ≤ s) :
    bterm s ((k : ℝ) / s) i ≤ bterm s ((k : ℝ) / s) k := by
  set q : ℝ := (k : ℝ) / s with hq
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hkR : (k : ℝ) < s := by exact_mod_cast hks
  have hk0R : (0 : ℝ) < k := by exact_mod_cast hk0
  have hq0 : 0 < q := div_pos hk0R hs
  have hq1 : q < 1 := (div_lt_one hs).mpr hkR
  have hqs : q * s = k := by rw [hq]; field_simp
  -- increasing up to k
  have up : ∀ j, j < k → bterm s q j ≤ bterm s q (j + 1) := by
    intro j hj
    have hjs : j < s := by omega
    have e := bterm_succ s q hjs
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hpos : 0 < ((j : ℝ) + 1) * (1 - q) := by positivity
    have hT := bterm_nonneg s hq0.le hq1.le j
    -- (s - j) q ≥ (j+1)(1-q)  ⇔ s q - j ≥ 1 - ... : s q = k ≥ j + 1
    have hineq : ((j : ℝ) + 1) * (1 - q) ≤ (s - j) * q := by nlinarith
    have : bterm s q j * (((j : ℝ) + 1) * (1 - q)) ≤ bterm s q (j + 1) * (((j : ℝ) + 1) * (1 - q)) := by
      nlinarith [mul_le_mul_of_nonneg_left hineq hT]
    exact le_of_mul_le_mul_right this hpos
  have down : ∀ j, k ≤ j → j < s → bterm s q (j + 1) ≤ bterm s q j := by
    intro j hj hjs
    have e := bterm_succ s q hjs
    have hjk : (k : ℝ) ≤ j := by exact_mod_cast hj
    have hpos : 0 < ((j : ℝ) + 1) * (1 - q) := by
      have : 0 < 1 - q := by linarith
      positivity
    have hT := bterm_nonneg s hq0.le hq1.le j
    have hineq : (s - j) * q ≤ ((j : ℝ) + 1) * (1 - q) := by nlinarith
    have : bterm s q (j + 1) * (((j : ℝ) + 1) * (1 - q)) ≤ bterm s q j * (((j : ℝ) + 1) * (1 - q)) := by
      nlinarith [mul_le_mul_of_nonneg_left hineq hT]
    exact le_of_mul_le_mul_right this hpos
  rcases le_or_gt i k with h | h
  · -- induction on k - i
    have : ∀ m, ∀ j, j + m = k → bterm s q j ≤ bterm s q k := by
      intro m
      induction m with
      | zero => intro j hj; simp at hj; rw [hj]
      | succ m ih =>
        intro j hj
        exact (up j (by omega)).trans (ih (j + 1) (by omega))
    exact this (k - i) i (by omega)
  · have : ∀ j, k ≤ j → j ≤ s → bterm s q j ≤ bterm s q k := by
      intro j hj hjs
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hkj ih => exact (down j hkj (by omega)).trans (ih (by omega))
    exact this i h.le hi

lemma binom_mode_bound {s k : ℕ} (hs : 1 ≤ s) (hk : k ≤ s) :
    1 / ((s : ℝ) + 1) ≤ (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (1 - (k : ℝ) / s) ^ (s - k) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rcases Nat.eq_zero_or_pos k with h0 | hk0
  · subst h0
    simp
    rw [inv_le_one₀ (by positivity)]
    linarith
  rcases eq_or_lt_of_le hk with hks | hks
  · subst hks
    have : (k : ℝ) / k = 1 := div_self hsR.ne'
    simp [this]
    rw [inv_le_one₀ (by positivity)]
    linarith
  have hsum := bterm_sum s ((k : ℝ) / s)
  have hle : ∑ i ∈ Finset.range (s + 1), bterm s ((k : ℝ) / s) i ≤
      ∑ _i ∈ Finset.range (s + 1), bterm s ((k : ℝ) / s) k :=
    Finset.sum_le_sum fun i hi => bterm_mode hk0 hks i (by simpa [Nat.lt_succ_iff] using hi)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  rw [div_le_iff₀ (by positivity)]
  unfold bterm at hle
  push_cast at hle
  linarith

end MHx_L24

end

section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix MeasureTheory ProbabilityTheory

namespace MHx_L24

/-- Bernoulli(q) on `Bool`. -/
noncomputable def bern (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)

lemma bern_toReal (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    ((bern q h0 h1) b).toReal = if b then q else 1 - q := by
  cases b <;> simp [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal, h0, sub_nonneg.mpr h1]

/-- centred indicator -/
noncomputable def gB (q : ℝ) (b : Bool) : ℝ := (if b then (1 : ℝ) else 0) - q

lemma abs_gB_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : |gB q b| ≤ 1 := by
  unfold gB; cases b <;> simp <;> rw [abs_le] <;> constructor <;> linarith

lemma integral_bern {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (h : Bool → E) :
    ∫ b, h b ∂(bern q h0 h1).toMeasure = q • h true + (1 - q) • h false := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool, bern_toReal, bern_toReal]
  simp

/-- The product measure. -/
noncomputable def muB (s : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Measure (Fin s → Bool) :=
  Measure.pi (fun _ => (bern q h0 h1).toMeasure)

instance (s : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsProbabilityMeasure (muB s q h0 h1) := by
  unfold muB; infer_instance

lemma integral_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : ℕ} (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin s) (h : Bool → E) :
    ∫ ω, h (ω j) ∂(muB s q h0 h1) = q • h true + (1 - q) • h false := by
  unfold muB
  rw [integral_comp_eval (AEStronglyMeasurable.of_discrete), integral_bern]

/-- The random summands. -/
noncomputable def Xs {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (j : Fin s) (b : Bool) :
    Matrix (Fin r) (Fin r) ℂ :=
  ((gB q b : ℝ) : ℂ) • cplx (colP F j)

lemma Xs_eq {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (j : Fin s) (b : Bool) :
    Xs F q j b = cplx (gB q b • colP F j) := by
  rw [Xs, cplx_smul]

lemma Xs_herm {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (j : Fin s) (b : Bool) :
    (Xs F q j b).IsHermitian := by
  rw [Xs_eq]; exact cplx_herm _ (by rw [transpose_smul, colP_symm])

lemma norm_Xs_le {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (j : Fin s) (b : Bool) : ‖Xs F q j b‖ ≤ ∑ a, F a j ^ 2 := by
  rw [Xs, norm_smul]
  have h2 : ‖((gB q b : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_gB_le q h0 h1 b
  have h3 : ‖cplx (colP F j)‖ ≤ ∑ a, F a j ^ 2 :=
    (norm_cplx_le _).trans (norm_vecMulVec_le _)
  calc ‖((gB q b : ℝ) : ℂ)‖ * ‖cplx (colP F j)‖ ≤ 1 * ‖cplx (colP F j)‖ := by
        gcongr
    _ ≤ _ := by rw [one_mul]; exact h3

lemma sum_Xs {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (ω : Fin s → Bool) :
    ∑ j, Xs F q j (ω j) = cplx (∑ j, gB q (ω j) • colP F j) := by
  rw [cplx_sum]; exact Finset.sum_congr rfl fun j _ => Xs_eq F q j (ω j)

lemma cplx_rsmul {n : Type*} (a : ℝ) (M : Matrix n n ℝ) : a • cplx M = cplx (a • M) := by
  ext; simp [cplx]

lemma cplx_add {n : Type*} (M N : Matrix n n ℝ) : cplx (M + N) = cplx M + cplx N := by
  ext; simp [cplx]

lemma cplx_zero {n : Type*} : cplx (0 : Matrix n n ℝ) = 0 := by
  ext; simp [cplx]

lemma integral_X {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (k : Fin s) : ∫ ω, Xs F q k (ω k) ∂(muB s q h0 h1) = 0 := by
  rw [integral_coord q h0 h1 k (Xs F q k), Xs_eq, Xs_eq, cplx_rsmul, cplx_rsmul, ← cplx_add,
    smul_smul, smul_smul, ← add_smul]
  have : q * gB q true + (1 - q) * gB q false = 0 := by simp [gB]; ring
  rw [this, zero_smul, cplx_zero]

lemma integral_X_sq {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (k : Fin s) : ∫ ω, Xs F q k (ω k) ^ 2 ∂(muB s q h0 h1) =
      cplx ((q * (1 - q)) • (colP F k * colP F k)) := by
  rw [integral_coord q h0 h1 k (fun b => Xs F q k b ^ 2)]
  simp only [Xs_eq, sq, ← cplx_mul, smul_mul_smul, cplx_rsmul, ← cplx_add, smul_smul, ← add_smul]
  congr 2
  simp [gB]; ring

lemma tail_bound {r s : ℕ} (hr : 1 ≤ r) (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (h0 : 0 ≤ q)
    (h1 : q ≤ 1) (c : ℝ) (hcol : ∀ j, ∑ a, F a j ^ 2 ≤ c ^ 2) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ q * c ^ 2 * ‖F‖ ^ 2 ∧ ∀ t' : ℝ, 0 ≤ t' →
      ((muB s q h0 h1) {ω | t' ≤ TroppMatrixConcentration.lambdaMax
          (cplx (∑ j, gB q (ω j) • colP F j))}).toReal ≤
        TroppMatrixConcentration.bernsteinTail r v (c ^ 2) t' := by
  have : NeZero r := ⟨by omega⟩
  set μ := muB s q h0 h1
  let X : Fin s → (Fin s → Bool) → Matrix (Fin r) (Fin r) ℂ := fun j ω => Xs F q j (ω j)
  have hMeas : ∀ k, Measurable (X k) := fun k => measurable_of_countable _
  have hHerm : ∀ k, ∀ᵐ ω ∂μ, (X k ω).IsHermitian := fun k => ae_of_all _ fun ω => Xs_herm _ _ _ _
  have hL2 : ∀ k, MemLp (X k) 2 μ := fun k =>
    MemLp.of_bound AEStronglyMeasurable.of_discrete (∑ a, F a k ^ 2)
      (ae_of_all _ fun ω => norm_Xs_le F q h0 h1 k (ω k))
  have hIndep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ => (bern q h0 h1).toMeasure) (X := fun j b => Xs F q j b)
      (fun _ => (measurable_of_countable _).aemeasurable)
  have hMean : ∀ k, (∫ ω, X k ω ∂μ) = 0 := fun k => integral_X F q h0 h1 k
  have hBound : ∀ k, ∀ᵐ ω ∂μ, TroppMatrixConcentration.lambdaMax (X k ω) ≤ c ^ 2 :=
    fun k => ae_of_all _ fun ω =>
      ((lambdaMax_le_norm (Xs_herm F q k (ω k))).trans (norm_Xs_le F q h0 h1 k (ω k))).trans
        (hcol k)
  have hB := TroppMatrixConcentration.hermitian_bernstein μ X (c ^ 2) (sq_nonneg c) hMeas hHerm
    hL2 hIndep hMean hBound
  simp only at hB
  obtain ⟨hv, -, htail⟩ := hB
  rw [hv] at htail
  refine ⟨TroppMatrixConcentration.spectralNorm (∑ k, ∫ ω, X k ω ^ 2 ∂μ), norm_nonneg _, ?_,
    fun t' ht' => ?_⟩
  · have e : (∑ k, ∫ ω, X k ω ^ 2 ∂μ) = cplx (F * diagonal (fun j => (q * (1 - q)) * ∑ a, F a j ^ 2) * Fᵀ) := by
      rw [← sum_sq_colP, cplx_sum]
      exact Finset.sum_congr rfl fun k _ => integral_X_sq F q h0 h1 k
    show ‖∑ k, ∫ ω, X k ω ^ 2 ∂μ‖ ≤ _
    rw [e]
    refine (norm_cplx_le _).trans ?_
    refine norm_FDFt_le F _ (q * c ^ 2) (fun j => ?_) (by positivity)
    have hS : 0 ≤ ∑ a, F a j ^ 2 := by positivity
    have hq : 0 ≤ q * (1 - q) := mul_nonneg h0 (by linarith)
    rw [abs_of_nonneg (mul_nonneg hq hS)]
    have := hcol j
    have : q * (1 - q) ≤ q := by nlinarith
    nlinarith
  · have := htail t' ht'
    convert this using 4
    ext ω
    simp only [X, sum_Xs]

end MHx_L24

end

section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix MeasureTheory ProbabilityTheory WithLp

namespace MHx_L24

lemma bad_imp {r s : ℕ} (F : Matrix (Fin r) (Fin s) ℝ) (q : ℝ) (hq0 : 0 ≤ q)
    (I : Finset (Fin s)) (a : ℝ) (ha0 : 0 ≤ a) (ha : q * ‖F‖ ^ 2 ≤ a ^ 2)
    (hbad : a < ‖F.submatrix id (fun j : I => (j : Fin s))‖) :
    a ^ 2 - q * ‖F‖ ^ 2 < TroppMatrixConcentration.lambdaMax
      (cplx (∑ j, gB q (decide (j ∈ I)) • colP F j)) := by
  set FI := F.submatrix id (fun j : I => (j : Fin s))
  have hT : a < ‖FIᵀ‖ := by rwa [norm_transpose_real]
  rw [l2_opNorm_def] at hT
  obtain ⟨x, hx1, hx⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm _ hT
  set u : Fin s → ℝ := fun j => ∑ b, F b j * x b with hu
  have hN : ‖((toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) FIᵀ x‖ ^ 2 =
      ∑ j ∈ I, u j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort I]
    rfl
  have hxF : ∑ j, u j ^ 2 ≤ ‖F‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := Fᵀ.l2_opNorm_mulVec x
    rw [norm_transpose_real] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow] at h2
    exact h2
  have hxx : (⇑x : Fin r → ℝ) ⬝ᵥ ⇑x = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hM : (cplx (∑ j, gB q (decide (j ∈ I)) • colP F j)).IsHermitian := by
    refine cplx_herm _ ?_
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, colP_symm]
  have hQ := rayleigh_real _ hM ⇑x
  rw [quad_colP, hxx] at hQ
  have hsplit : ∑ j, gB q (decide (j ∈ I)) * (∑ a, F a j * x a) ^ 2 =
      ∑ j ∈ I, u j ^ 2 - q * ∑ j, u j ^ 2 := by
    simp only [gB, decide_eq_true_eq, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum, hu]
  rw [hsplit] at hQ
  set L := TroppMatrixConcentration.lambdaMax (cplx (∑ j, gB q (decide (j ∈ I)) • colP F j))
  have hN' : a ^ 2 < ∑ j ∈ I, u j ^ 2 := by
    rw [← hN]
    exact pow_lt_pow_left₀ hx ha0 two_ne_zero
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith
  have hF2 : q * ∑ j, u j ^ 2 ≤ q * ‖F‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hq0
    nlinarith [sq_nonneg ‖F‖]
  have hpos : 0 < L * ‖x‖ ^ 2 := by linarith
  have hLpos : 0 < L := by
    by_contra hL; push Not at hL
    nlinarith [sq_nonneg ‖x‖]
  nlinarith


lemma meas_point {s : ℕ} (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (I : Finset (Fin s)) :
    ((muB s q h0 h1) {fun j => decide (j ∈ I)}).toReal = q ^ I.card * (1 - q) ^ (s - I.card) := by
  unfold muB
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), bern_toReal,
    decide_eq_true_eq]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have e1 : (Finset.univ.filter fun j : Fin s => j ∈ I) = I := by ext; simp
  have e2 : (Finset.univ.filter fun j : Fin s => j ∉ I) = Iᶜ := by ext; simp
  rw [e1, e2, Finset.card_compl, Fintype.card_fin]

theorem key24 {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : k ≤ s)
    (F : Matrix (Fin r) (Fin s) ℝ) (c : ℝ)
    (hc : IsGreatest (Set.range fun j : Fin s => Real.sqrt (∑ i, F i j ^ 2)) c)
    (t : ℝ) (ht : 0 < t) {P : Finset (Fin s) → Prop} {inst : DecidablePred P}
    (hP : ∀ I, P I ↔ Real.sqrt ((k : ℝ) / s) * ‖F‖ + c * Real.sqrt t <
        ‖F.submatrix id fun j : I => (j : Fin s)‖) :
    (((Finset.powersetCard k (Finset.univ : Finset (Fin s))).filter P).card : ℝ) ≤
      (r : ℝ) * ((s : ℝ) + 1) * Real.exp (-t) *
        ((Finset.powersetCard k (Finset.univ : Finset (Fin s))).card : ℝ) := by
  set S := Finset.powersetCard k (Finset.univ : Finset (Fin s)) with hS
  set B := S.filter P with hB
  have hSc : (S.card : ℝ) = s.choose k := by simp [S, Finset.card_powersetCard]
  have hcol : ∀ j, ∑ a, F a j ^ 2 ≤ c ^ 2 := by
    intro j
    have h1 : Real.sqrt (∑ a, F a j ^ 2) ≤ c := hc.2 ⟨j, rfl⟩
    have h2 := Real.sq_sqrt (show 0 ≤ ∑ a, F a j ^ 2 by positivity)
    have h3 := Real.sqrt_nonneg (∑ a, F a j ^ 2)
    nlinarith
  have hc0 : 0 ≤ c := by
    obtain ⟨j, hj⟩ := hc.1; rw [← hj]; exact Real.sqrt_nonneg _
  have hrhs0 : 0 ≤ (r : ℝ) * ((s : ℝ) + 1) * Real.exp (-t) * S.card := by positivity
  rcases eq_or_lt_of_le hc0 with hc0' | hcpos
  · have hF : F = 0 := by
      ext a j
      have h1 := hcol j
      rw [← hc0'] at h1
      have h2 : ∑ a, F a j ^ 2 = 0 := le_antisymm (by simpa using h1) (by positivity)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 a
        (Finset.mem_univ _)
      simpa using h3
    have hB0 : B = ∅ := by
      rw [hB, Finset.filter_eq_empty_iff]
      intro I _ hPI
      rw [hP, hF, ← hc0'] at hPI
      simp at hPI
    rw [hB0]; simpa using hrhs0
  set q : ℝ := (k : ℝ) / s with hqdef
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h0 : 0 ≤ q := by positivity
  have h1 : q ≤ 1 := by rw [hqdef, div_le_one hsR]; exact_mod_cast hk
  obtain ⟨v, hv0, hvV, htail⟩ := tail_bound hr F q h0 h1 c hcol
  set V := q * c ^ 2 * ‖F‖ ^ 2 with hV
  set A := Real.sqrt (2 * V * t) with hA
  set t' := A + 2 / 3 * c ^ 2 * t with ht'
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hV0 : 0 ≤ V := by positivity
  have hA2 : A ^ 2 = 2 * V * t := Real.sq_sqrt (by positivity)
  have hBt : 0 < 2 / 3 * c ^ 2 * t := by positivity
  have ht'0 : 0 < t' := by linarith
  have hprob : ((muB s q h0 h1) {ω | t' ≤ TroppMatrixConcentration.lambdaMax
          (cplx (∑ j, gB q (ω j) • colP F j))}).toReal ≤ r * Real.exp (-t) := by
    refine (htail t' ht'0.le).trans ?_
    unfold TroppMatrixConcentration.bernsteinTail
    have hden : 0 < v + c ^ 2 * t' / 3 := by positivity
    rw [if_neg hden.ne']
    gcongr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
    nlinarith [mul_nonneg hA0 hBt.le]
  set a := Real.sqrt q * ‖F‖ + c * Real.sqrt t with ha
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt h0
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hcross : 0 ≤ Real.sqrt q * ‖F‖ * (c * Real.sqrt t) := by positivity
  have ha0 : 0 ≤ a := by positivity
  have ha2 : q * ‖F‖ ^ 2 ≤ a ^ 2 := by nlinarith
  have ht'a : t' ≤ a ^ 2 - q * ‖F‖ ^ 2 := by
    have hAle : A ≤ 2 * (Real.sqrt q * ‖F‖ * (c * Real.sqrt t)) := by
      rw [hA]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : (2 * (Real.sqrt q * ‖F‖ * (c * Real.sqrt t))) ^ 2 =
          4 * (Real.sqrt q ^ 2) * ‖F‖ ^ 2 * c ^ 2 * Real.sqrt t ^ 2 := by ring
      rw [this, hsq, hst, hV]
      nlinarith [sq_nonneg ‖F‖, sq_nonneg c]
    have e : a ^ 2 = Real.sqrt q ^ 2 * ‖F‖ ^ 2 + 2 * (Real.sqrt q * ‖F‖ * (c * Real.sqrt t)) +
        c ^ 2 * Real.sqrt t ^ 2 := by rw [ha]; ring
    rw [e, hsq, hst]
    have : 0 ≤ c ^ 2 * t := by positivity
    show A + 2 / 3 * c ^ 2 * t ≤ _
    linarith
  let ωm : Finset (Fin s) → (Fin s → Bool) := fun I j => decide (j ∈ I)
  have hinj : ∀ I ∈ B, ∀ J ∈ B, ωm I = ωm J → I = J := by
    intro I _ J _ h
    ext j
    have := congrFun h j
    simpa [ωm] using this
  have hmem : ∀ I ∈ B, ωm I ∈ {ω : Fin s → Bool | t' ≤ TroppMatrixConcentration.lambdaMax
          (cplx (∑ j, gB q (ω j) • colP F j))} := by
    intro I hI
    rw [hB, Finset.mem_filter, hP] at hI
    have := bad_imp F q h0 I a ha0 ha2 hI.2
    show t' ≤ _
    linarith
  have hw : ∀ I ∈ B, ((muB s q h0 h1) {ωm I}).toReal = q ^ k * (1 - q) ^ (s - k) := by
    intro I hI
    have hIk : I.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
    rw [← hIk]; exact meas_point q h0 h1 I
  have hsum : (B.card : ℝ) * (q ^ k * (1 - q) ^ (s - k)) ≤ r * Real.exp (-t) := by
    refine le_trans ?_ hprob
    have e : ∑ I ∈ B, ((muB s q h0 h1) {ωm I}).toReal = (B.card : ℝ) * (q ^ k * (1 - q) ^ (s - k)) := by
      rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul]
    rw [← e, ← ENNReal.toReal_sum (fun I _ => measure_ne_top _ _)]
    rw [← Finset.sum_image (f := fun ω => (muB s q h0 h1) {ω}) hinj, sum_measure_singleton]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro ω hω
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hω
    obtain ⟨I, hI, rfl⟩ := hω
    exact hmem I hI
  have hmode := binom_mode_bound hs hk
  rw [← hqdef] at hmode
  rw [hSc]
  set w := q ^ k * (1 - q) ^ (s - k) with hw'
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ s.choose k := Nat.cast_nonneg _
  have hmode' : 1 ≤ ((s : ℝ) + 1) * ((s.choose k : ℝ) * w) := by
    rw [div_le_iff₀ (by positivity)] at hmode
    rw [hw']; nlinarith
  calc (B.card : ℝ) ≤ B.card * (((s : ℝ) + 1) * ((s.choose k : ℝ) * w)) :=
        le_mul_of_one_le_right hB0 hmode'
    _ = (B.card * w) * (((s : ℝ) + 1) * s.choose k) := by ring
    _ ≤ (r * Real.exp (-t)) * (((s : ℝ) + 1) * s.choose k) := by gcongr
    _ = _ := by ring

end MHx_L24

end

open MildHamilton.Main

theorem solution {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : k ≤ s)
    (F : Matrix (Fin r) (Fin s) ℝ) (c : ℝ)
    (hc : IsGreatest (Set.range fun j : Fin s => Real.sqrt (∑ i, F i j ^ 2)) c)
    (t : ℝ) (ht : 0 < t) :
    UniformProbLE (Finset.powersetCard k (Finset.univ : Finset (Fin s)))
      (fun I => Real.sqrt ((k : ℝ) / s) * opNorm F + c * Real.sqrt t <
        opNorm (F.submatrix id fun j : I => (j : Fin s)))
      ((r : ℝ) * ((s : ℝ) + 1) * Real.exp (-t)) := by
  unfold UniformProbLE opNorm
  exact MHx_L24.key24 hr hs hk F c hc t ht (fun I => Iff.rfl)
