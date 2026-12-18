-- Prove2me | solution 1 for OptLindbladSim.proposition_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:45:49.131892+00:00
-- url     : https://prove2.me/submissions/2d198ff3-8711-483a-98cb-e0d242c238ca

import Theorems.hex_a4.hex_d1.Thm_OptLindbladSim_lemma_6_1
import Theorems.hex_2c.hex_40.Thm_OptLindbladSim_lemma_6_3
import Theorems.hex_4e.hex_2d.Thm_OptLindbladSim_lemma_5_1
import Theorems.hex_34.hex_51.Thm_OptLindbladSim_proposition_4_1
import Theorems.hex_f5.hex_41.Thm_OptLindbladSim_proposition_6_2

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation
open scoped Matrix.Norms.L2Operator

namespace W61P

lemma spectral_eq' {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :
    spectral A = ‖A‖ := by
  unfold spectral
  congr

lemma norm_one_le' {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

lemma isometry_norm_le' {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (X : Matrix a b ℂ) (h : Xᴴ * X = 1) : ‖X‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [h] at h1
  have h2 := norm_one_le' (n := b)
  nlinarith [norm_nonneg X]

/-- 0/1 matrix of a function. -/
def fmat {Y T : Type} [DecidableEq Y] (f : T → Y) : Matrix Y T ℂ :=
  fun y t => if y = f t then 1 else 0

lemma fmat_isometry {Y T : Type} [Fintype Y] [DecidableEq Y] [DecidableEq T] (f : T → Y)
    (hf : Function.Injective f) : (fmat f)ᴴ * fmat f = 1 := by
  ext t u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fmat, Matrix.one_apply]
  rw [Finset.sum_eq_single (f u)]
  · by_cases h : t = u
    · subst h; simp
    · simp [hf.ne h, Ne.symm (hf.ne h), h]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blk_eq {P K A B : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (S : Matrix (P ⊕ K) (P ⊕ K) ℂ) (f : A → P ⊕ K) (g : B → P ⊕ K) :
    (fmat f)ᴴ * S * fmat g = fun a b => S (f a) (g b) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fmat]
  rw [Finset.sum_eq_single (g b)]
  · rw [Finset.sum_eq_single (f a)]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma unitary_norm_le {n : Type} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ)
    (hS : LindbladQueryOptimal.Simulation.unitary S) : ‖S‖ ≤ 1 :=
  isometry_norm_le' S hS.1

lemma blk01_norm_le {P K : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (S : Matrix (P ⊕ K) (P ⊕ K) ℂ) (hS : LindbladQueryOptimal.Simulation.unitary S) :
    ‖blk01 S‖ ≤ 1 := by
  have h : blk01 S = (fmat (Sum.inl : P → P ⊕ K))ᴴ * S * fmat (Sum.inr : K → P ⊕ K) := by
    rw [blk_eq]; ext a b; rfl
  rw [h]
  have h1 : ‖(fmat (Sum.inl : P → P ⊕ K))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le' _ (fmat_isometry _ Sum.inl_injective)
  have h2 : ‖fmat (Sum.inr : K → P ⊕ K)‖ ≤ 1 :=
    isometry_norm_le' _ (fmat_isometry _ Sum.inr_injective)
  have h3 := unitary_norm_le S hS
  calc ‖(fmat (Sum.inl : P → P ⊕ K))ᴴ * S * fmat (Sum.inr : K → P ⊕ K)‖
      ≤ ‖(fmat (Sum.inl : P → P ⊕ K))ᴴ * S‖ * ‖fmat (Sum.inr : K → P ⊕ K)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(fmat (Sum.inl : P → P ⊕ K))ᴴ‖ * ‖S‖) * ‖fmat (Sum.inr : K → P ⊕ K)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * 1) * 1 := by
        gcongr
    _ = 1 := by norm_num

lemma blk11_norm_le {P K : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (S : Matrix (P ⊕ K) (P ⊕ K) ℂ) (hS : LindbladQueryOptimal.Simulation.unitary S) :
    ‖blk11 S‖ ≤ 1 := by
  have h : blk11 S = (fmat (Sum.inr : K → P ⊕ K))ᴴ * S * fmat (Sum.inr : K → P ⊕ K) := by
    rw [blk_eq]; ext a b; rfl
  rw [h]
  have h1 : ‖(fmat (Sum.inr : K → P ⊕ K))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le' _ (fmat_isometry _ Sum.inr_injective)
  have h2 : ‖fmat (Sum.inr : K → P ⊕ K)‖ ≤ 1 :=
    isometry_norm_le' _ (fmat_isometry _ Sum.inr_injective)
  have h3 := unitary_norm_le S hS
  calc ‖(fmat (Sum.inr : K → P ⊕ K))ᴴ * S * fmat (Sum.inr : K → P ⊕ K)‖
      ≤ ‖(fmat (Sum.inr : K → P ⊕ K))ᴴ * S‖ * ‖fmat (Sum.inr : K → P ⊕ K)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(fmat (Sum.inr : K → P ⊕ K))ᴴ‖ * ‖S‖) * ‖fmat (Sum.inr : K → P ⊕ K)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * 1) * 1 := by
        gcongr
    _ = 1 := by norm_num

lemma pow_norm_le_one {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1)
    (k : ℕ) : ‖X ^ k‖ ≤ 1 := by
  induction k with
  | zero => simpa using norm_one_le' (n := n)
  | succ k ih =>
    rw [pow_succ]
    calc ‖X ^ k * X‖ ≤ ‖X ^ k‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num

lemma gPoly_norm_le {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) : ‖Polynomial.aeval X (gPoly N)‖ ≤ 1 := by
  unfold gPoly
  rw [map_mul, Polynomial.aeval_C, map_sum, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul]
  have hsmul : ∀ (r : ℝ) (M : Matrix n n ℂ), r • M = (r : ℂ) • M := by
    intro r M; ext i j; simp
  rw [hsmul, norm_smul]
  have hs : ‖∑ k ∈ Finset.range N, Polynomial.aeval X ((Polynomial.X : Polynomial ℝ) ^ k)‖ ≤ N := by
    calc ‖∑ k ∈ Finset.range N, Polynomial.aeval X ((Polynomial.X : Polynomial ℝ) ^ k)‖
        ≤ ∑ k ∈ Finset.range N, ‖Polynomial.aeval X ((Polynomial.X : Polynomial ℝ) ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [map_pow, Polynomial.aeval_X]
          exact pow_norm_le_one X hX k
      _ = N := by simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, Polynomial.aeval X ((Polynomial.X : Polynomial ℝ) ^ k)‖
      ≤ (N : ℝ)⁻¹ * N := by gcongr
    _ = 1 := inv_mul_cancel₀ hNpos.ne'

lemma dot_self_re {n : Type} [Fintype n] (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma psd_norm_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℂ) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ((τ : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef) : ‖A‖ ≤ Real.sqrt τ := by
  have hdot : ∀ v : n → ℂ, (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ τ * (star v ⬝ᵥ v).re := by
    intro v
    have h1 := h.dotProduct_mulVec_nonneg v
    have h2 : star v ⬝ᵥ (((τ : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A) *ᵥ v) =
        (τ : ℂ) * (star v ⬝ᵥ v) - star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec]
    rw [h2] at h1
    have h3 := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h3
    linarith
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg τ)
  intro x
  have hx : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (Real.sqrt τ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hτ, EuclideanSpace.norm_sq_eq]
    have := hdot (WithLp.ofLp x)
    rw [dot_self_re, dot_self_re] at this
    simpa using this
  have h0 : 0 ≤ Real.sqrt τ * ‖x‖ := mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp hx

end W61P

namespace W61P

lemma embed0_iso {J m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsIsometry (embed0 (J := J) (m := m) (ι := ι)) := by
  have h : embed0 (J := J) (m := m) (ι := ι) = fmat (fun y : ι => ((0 : Str J m), y)) := by
    ext o y
    simp only [embed0, fmat, Prod.ext_iff]
  unfold IsIsometry
  rw [h]
  exact fmat_isometry _ (fun a b hab => by simpa using hab)

lemma aeval_sum_smul {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (s : Finset ℕ)
    (c : ℕ → ℝ) (p : ℕ → Polynomial ℝ) :
    Polynomial.aeval X (∑ N ∈ s, Polynomial.C (c N) * p N) =
      ∑ N ∈ s, ((c N : ℝ) : ℂ) • Polynomial.aeval X (p N) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro N _
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul]
  ext i j
  simp

end W61P

open W61P in
theorem solution {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (oH : AH) (oB : AB)
    (t αH αB : ℝ) (ht : 0 ≤ t) (hαH : 0 < αH) (hαB : 0 < αB) (q : ℕ) (hq : 1 ≤ q)
    (hαδ : alphaTot αH αB * (t / J) ≤ 1 / 2) (hJq : 8 * q ≤ J)
    (hqτ : C0 * (alphaTot αH αB * t) ≤ q)
    (F : ∀ N : ℕ, Op (Fin N)) (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N)) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c : SCircuit (Glob J m AH AB ι) C)
      (ιin : Matrix (Bool × Glob J m AH AB ι × C) ι ℂ)
      (ιout : Matrix (Bool × Glob J m AH AB ι × C) (Pub J m ι) ℂ),
      c.calls ≤ 20 * q ∧ c.IsUnitaryCircuit ∧
      ∀ (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)),
        IsHermBlockEnc oH αH UH H → IsJumpEnc oB αB UB L →
        IsProjUnitaryEnc (c.eval (Strans J oH oB (t / J) αH αB UH UB)) ιin ιout 2
            (∑ N ∈ Finset.Icc 1 (20 * q), ((lamCoef q N : ℝ) : ℂ) •
              reuseP (Strans J oH oB (t / J) αH αB UH UB) embed0 (F N)) ∧
          spectral (WJ J (t / J) H L -
            ∑ N ∈ Finset.Icc 1 (20 * q), ((lamCoef q N : ℝ) : ℂ) •
              reuseP (Strans J oH oB (t / J) αH αB UH UB) embed0 (F N)) ≤
            etaQ (alphaTot αH αB * t) q := by
  obtain ⟨hQ, -, hsum1, hsumabs⟩ := lemma_6_3 q hq
  have hR : 1 ≤ 20 * q := by omega
  have hΛ : 0 < ∑ N ∈ Finset.Icc 1 (20 * q), |lamCoef q N| := by rw [hsumabs]; norm_num
  obtain ⟨C, hC1, hC2, c, ιin, ιout, hcalls, hunit, henc⟩ :=
    lemma_6_1 (P := Pub J m ι) (K := KIdx J m AH AB ι) embed0 embed0_iso F hF (20 * q) hR
      (lamCoef q) hΛ
  refine ⟨C, hC1, hC2, c, ιin, ιout, hcalls, hunit, ?_⟩
  intro H L UH UB hUH hUB
  have hJ : 1 ≤ J := by omega
  obtain ⟨hSu, hS, hΓ⟩ := proposition_4_1 J hJ oH oB t αH αB ht hαH hαB H L UH UB hUH hUB
  refine ⟨?_, ?_⟩
  · have h := henc _ hSu
    rw [hsumabs] at h
    exact h
  · set S := Strans J oH oB (t / J) αH αB UH UB with hSdef
    set Γ := GammaT J oH oB (t / J) αH αB H L UH UB with hΓdef
    set W := WJ J (t / J) H L with hWdef
    set X := blk11 S with hXdef
    have hτ : 0 ≤ alphaTot αH αB * t := by
      unfold alphaTot; positivity
    -- the error identity of Lemma 5.1, summed with Σ λ_N = 1
    have hW1 : ∑ N ∈ Finset.Icc 1 (20 * q), ((lamCoef q N : ℝ) : ℂ) • W = W := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum1, Complex.ofReal_one, one_smul]
    have hdiff : W - ∑ N ∈ Finset.Icc 1 (20 * q), ((lamCoef q N : ℝ) : ℂ) • reuseP S embed0 (F N) =
        blk01 S * (Polynomial.aeval X (QPoly q) * Γ) := by
      conv_lhs => rw [← hW1]
      rw [← Finset.sum_sub_distrib, hQ, aeval_sum_smul, Matrix.sum_mul, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
      rw [← smul_sub, lemma_5_1 S embed0 Γ W hS N hN1 (F N) (hF N hN1), Matrix.smul_mul,
        Matrix.mul_smul]
    rw [hdiff, spectral_eq']
    have hQF : Polynomial.aeval X (QPoly q) =
        Polynomial.aeval X (FPoly q) * Polynomial.aeval X (gPoly (12 * q)) := by
      unfold QPoly; rw [map_mul]
    have hF62 : ‖Polynomial.aeval X (FPoly q)‖ ≤ (C0 * (alphaTot αH αB * t) / q) ^ q := by
      have h := proposition_6_2 J oH oB t αH αB ht hαH hαB q hq hαδ hJq hqτ H L UH UB hUH hUB
      rw [spectral_eq'] at h
      exact h
    have hX1 : ‖X‖ ≤ 1 := blk11_norm_le S hSu
    have hg : ‖Polynomial.aeval X (gPoly (12 * q))‖ ≤ 1 := gPoly_norm_le X hX1 (12 * q) (by omega)
    have hS01 : ‖blk01 S‖ ≤ 1 := blk01_norm_le S hSu
    have hΓn : ‖Γ‖ ≤ Real.sqrt (alphaTot αH αB * t) := psd_norm_le Γ _ hτ hΓ
    have hC0 : 0 ≤ (C0 * (alphaTot αH αB * t) / q) ^ q := by
      apply pow_nonneg
      apply div_nonneg _ (Nat.cast_nonneg q)
      apply mul_nonneg _ hτ
      unfold C0; positivity
    rw [hQF]
    calc ‖blk01 S * (Polynomial.aeval X (FPoly q) * Polynomial.aeval X (gPoly (12 * q)) * Γ)‖
        ≤ ‖blk01 S‖ * ‖Polynomial.aeval X (FPoly q) * Polynomial.aeval X (gPoly (12 * q)) * Γ‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ ‖blk01 S‖ * (‖Polynomial.aeval X (FPoly q) * Polynomial.aeval X (gPoly (12 * q))‖ *
            ‖Γ‖) := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖blk01 S‖ * ((‖Polynomial.aeval X (FPoly q)‖ *
            ‖Polynomial.aeval X (gPoly (12 * q))‖) * ‖Γ‖) := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (((C0 * (alphaTot αH αB * t) / q) ^ q * 1) * Real.sqrt (alphaTot αH αB * t)) := by
          gcongr
      _ = etaQ (alphaTot αH αB * t) q := by
          unfold etaQ; ring
