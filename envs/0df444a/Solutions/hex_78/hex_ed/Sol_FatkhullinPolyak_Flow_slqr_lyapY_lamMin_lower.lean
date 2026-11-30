-- Prove2me | solution 1 for FatkhullinPolyak.Flow.slqr_lyapY_lamMin_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:48.235767+00:00
-- url     : https://prove2.me/submissions/6fa22b19-3acb-4cec-8a7d-ccb29ae790d5

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR
import Definitions.hex_8a.hex_5c.Def_FatkhullinPolyak_Flow_LPLConstant

namespace YLib

open Matrix Filter Topology FatkhullinPolyak.Flow

lemma aux_lcb_mem_spec {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ N ↔ (Matrix.scalar (Fin n) z - N).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rfl

lemma aux_lcb_hurwitz_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M) :
    IsHurwitz M.transpose := by
  intro z hz
  apply hM z
  rw [aux_lcb_mem_spec] at hz ⊢
  rw [← Matrix.det_transpose]
  convert hz using 2
  rw [Matrix.transpose_sub, Matrix.transpose_map]
  simp

lemma aux_lcb_det_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (M.map (algebraMap ℝ ℂ)).det = (M.det : ℂ) := by
  rw [show M.map (algebraMap ℝ ℂ) = (algebraMap ℝ ℂ).mapMatrix M from rfl, ← RingHom.map_det]
  rfl

lemma aux_lcb_one_sub_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M) :
    (1 - M).det ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
    rw [aux_lcb_mem_spec]
    have : Matrix.scalar (Fin n) (1 : ℂ) - M.map (algebraMap ℝ ℂ) = (1 - M).map (algebraMap ℝ ℂ) := by
      rw [Matrix.map_sub _ (fun a b => map_sub _ a b)]
      simp
    rw [this, aux_lcb_det_map, h]
    simp
  have := hM 1 h1
  norm_num at this


lemma aux_lcb_mem_spec' {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ N ↔ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]

lemma aux_lcb_re_div (z : ℂ) (hz : 1 ≤ ‖z‖) (hz1 : z + 1 ≠ 0) :
    0 ≤ ((z - 1) / (z + 1)).re := by
  rw [Complex.div_re]
  have hN : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hz1
  have h2 : 1 ≤ z.re * z.re + z.im * z.im := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  rw [← add_div]
  apply div_nonneg _ hN.le
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.add_im]
  nlinarith

lemma aux_lcb_T_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M) :
    ∀ z ∈ spectrum ℂ (((1 + M) * (1 - M)⁻¹).map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
  intro z hz
  have hG := aux_lcb_one_sub_det M hM
  have hGu : IsUnit (1 - M).det := isUnit_iff_ne_zero.mpr hG
  have hTG : (1 + M) * (1 - M)⁻¹ * (1 - M) = 1 + M := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGu, Matrix.mul_one]
  set f := algebraMap ℝ ℂ
  set T := (1 + M) * (1 - M)⁻¹
  set M' := M.map f
  have hmap : ∀ A B : Matrix (Fin n) (Fin n) ℝ, (A * B).map f = A.map f * B.map f :=
    fun A B => Matrix.map_mul
  have hTG' : T.map f * (1 - M') = 1 + M' := by
    have h1 : (1 - M).map f = 1 - M' := by
      rw [Matrix.map_sub _ (fun a b => map_sub _ a b)]; simp [M']
    have h2 : (1 + M).map f = 1 + M' := by
      rw [Matrix.map_add _ (fun a b => map_add _ a b)]; simp [M']
    rw [← h1, ← h2, ← hmap, hTG]
  rw [aux_lcb_mem_spec'] at hz
  have hdet : ((z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • M').det = 0 := by
    have : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T.map f) * (1 - M')
        = (z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • M' := by
      rw [Matrix.sub_mul, hTG', Matrix.smul_mul, Matrix.one_mul, smul_sub, sub_smul, add_smul,
        one_smul, one_smul]
      abel
    rw [← this, Matrix.det_mul, hz, zero_mul]
  by_contra hlt
  push Not at hlt
  by_cases hz1 : z + 1 = 0
  · have hz' : z = -1 := by linear_combination hz1
    rw [hz1, zero_smul, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, hz'] at hdet
    norm_num at hdet
  · set μ := (z - 1) / (z + 1)
    have hμ : μ ∈ spectrum ℂ M' := by
      rw [aux_lcb_mem_spec']
      have : (z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • M'
          = (z + 1) • (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M') := by
        rw [smul_sub, smul_smul]
        congr 2
        simp only [μ]
        field_simp
      rw [this, Matrix.det_smul] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left (pow_ne_zero _ hz1)
    have := hM μ hμ
    have := aux_lcb_re_div z hlt hz1
    linarith


section gelfand
open scoped Matrix.Norms.L2Operator NNReal ENNReal

lemma aux_lcb_cplx_pow_tendsto {n : ℕ} [NeZero n] (N' : Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ z ∈ spectrum ℂ N', ‖z‖ < 1) :
    Tendsto (fun k : ℕ => ‖N' ^ k‖) atTop (𝓝 0) := by
  have hsr : spectralRadius ℂ N' < ((1 : ℝ≥0) : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt N' (fun z hz => by
      have := hN z hz
      exact_mod_cast this)
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hsr
  have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius N'
  have hev := hg.eventually (gt_mem_nhds hr1)
  have hr2' : (r : ℝ) < 1 := by exact_mod_cast hr2
  apply squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr2')
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1 : ((‖N' ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) ^ (k : ℝ) < (r : ℝ≥0∞) ^ (k : ℝ) :=
    ENNReal.rpow_lt_rpow hk hkpos
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hkpos.ne', ENNReal.rpow_one,
    ENNReal.rpow_natCast] at h1
  have h2 : ‖N' ^ k‖₊ < r ^ k := by exact_mod_cast h1
  have h3 : (‖N' ^ k‖₊ : ℝ) < ((r ^ k : ℝ≥0) : ℝ) := by exact_mod_cast h2
  simpa using h3.le


lemma aux_lcb_cplx_pow_tendsto' {n : ℕ} [NeZero n] (N' : Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ z ∈ spectrum ℂ N', ‖z‖ < 1) (i j : Fin n) :
    Tendsto (fun k : ℕ => (N' ^ k) i j) atTop (𝓝 0) := by
  have h := tendsto_zero_iff_norm_tendsto_zero.mpr (aux_lcb_cplx_pow_tendsto N' hN)
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have := (hc.tendsto 0).comp h
  exact this

end gelfand


lemma aux_lcb_pow_tendsto {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ z ∈ spectrum ℂ (N.map (algebraMap ℝ ℂ)), ‖z‖ < 1) :
    Tendsto (fun k : ℕ => N ^ k) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun k : ℕ => N ^ k) = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    rw [this]; exact tendsto_const_nhds
  have : NeZero n := ⟨hn.ne'⟩
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h := aux_lcb_cplx_pow_tendsto' (N.map (algebraMap ℝ ℂ)) hN i j
  have h2 := (Complex.continuous_re.tendsto 0).comp h
  have hk : ∀ k : ℕ, ((N.map (algebraMap ℝ ℂ)) ^ k) i j = (((N ^ k) i j : ℝ) : ℂ) := by
    intro k
    have : (N.map (algebraMap ℝ ℂ)) ^ k = (N ^ k).map (algebraMap ℝ ℂ) := by
      change ((algebraMap ℝ ℂ).mapMatrix N) ^ k = (algebraMap ℝ ℂ).mapMatrix (N ^ k)
      rw [map_pow]
    rw [this]; rfl
  simp only [Function.comp_def, hk, Complex.ofReal_re, Complex.zero_re] at h2
  exact h2

lemma aux_lcb_stein {n : ℕ} (M Y W : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M)
    (hY : M.transpose * Y + Y * M + W = 0) :
    Y - ((1 + M) * (1 - M)⁻¹).transpose * Y * ((1 + M) * (1 - M)⁻¹)
      = (2 : ℝ) • (((1 - M)⁻¹).transpose * W * (1 - M)⁻¹) := by
  have hGu : IsUnit (1 - M).det := isUnit_iff_ne_zero.mpr (aux_lcb_one_sub_det M hM)
  have hGGi : (1 - M) * (1 - M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hGu
  set Gi := (1 - M)⁻¹
  have hW : W = -(M.transpose * Y + Y * M) := eq_neg_of_add_eq_zero_right hY
  have e1 : (1 - M).transpose * Y * (1 - M) - (1 + M).transpose * Y * (1 + M) = (2 : ℝ) • W := by
    rw [hW, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, two_smul]
    noncomm_ring
  have e2 : Y = Gi.transpose * ((1 - M).transpose * Y * (1 - M)) * Gi := by
    have : Gi.transpose * (1 - M).transpose = 1 := by
      rw [← Matrix.transpose_mul, hGGi, Matrix.transpose_one]
    calc Y = (Gi.transpose * (1 - M).transpose) * Y * ((1 - M) * Gi) := by
            rw [this, hGGi, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e3 : ((1 + M) * Gi).transpose * Y * ((1 + M) * Gi)
      = Gi.transpose * ((1 + M).transpose * Y * (1 + M)) * Gi := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e3, ← Matrix.smul_mul, ← Matrix.mul_smul, ← e1, Matrix.mul_sub, Matrix.sub_mul, ← e2]

lemma aux_lcb_lyap_unique {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M)
    (hX : M.transpose * X + X * M = 0) : X = 0 := by
  set T := (1 + M) * (1 - M)⁻¹
  have hs := aux_lcb_stein M X 0 hM (by rw [hX, add_zero])
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_eq_zero] at hs
  -- hs : X = T^T X T
  have hk : ∀ k : ℕ, (T ^ k).transpose * X * T ^ k = X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc T.transpose * (T ^ k).transpose * X * (T ^ k * T)
          = T.transpose * ((T ^ k).transpose * X * T ^ k) * T := by
            simp only [Matrix.mul_assoc]
        _ = X := by rw [ih, ← hs]
  have htend := aux_lcb_pow_tendsto T (aux_lcb_T_spec M hM)
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.transpose * X * A) := by
    fun_prop
  have h1 := (hc.tendsto 0).comp htend
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero] at h1
  have h2 : Tendsto (fun k : ℕ => (T ^ k).transpose * X * T ^ k) atTop (𝓝 X) := by
    simp only [hk]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 h1

lemma aux_lcb_lyap_exists_unique {n : ℕ} (M W : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M) :
    ∃! X : Matrix (Fin n) (Fin n) ℝ, M.transpose * X + X * M + W = 0 := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mulLeft ℝ M.transpose + LinearMap.mulRight ℝ M
  have hL : ∀ X, L X = M.transpose * X + X * M := fun X => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    exact aux_lcb_lyap_unique M X hM (by rw [← hL]; exact hX)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨X, hX⟩ := hsurj (-W)
  have hX' : M.transpose * X + X * M = -W := by rw [← hL]; exact hX
  refine ⟨X, ?_, fun Z hZ => ?_⟩
  · show M.transpose * X + X * M + W = 0
    rw [hX', neg_add_cancel]
  · have hZ' : M.transpose * Z + Z * M + W = 0 := hZ
    have := aux_lcb_lyap_unique M (Z - X) hM (by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      calc _ = (M.transpose * Z + Z * M + W) - (M.transpose * X + X * M + W) := by abel
        _ = 0 := by rw [hZ', hX', neg_add_cancel, sub_zero])
    exact sub_eq_zero.mp this


lemma aux_lcb_quad {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (A.transpose * B * A) *ᵥ u = (A *ᵥ u) ⬝ᵥ B *ᵥ (A *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

lemma aux_lcb_lyap_psd {n : ℕ} (M Y W : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M)
    (hW : ∀ v, 0 ≤ v ⬝ᵥ W *ᵥ v) (hY : M.transpose * Y + Y * M + W = 0) :
    ∀ v, 0 ≤ v ⬝ᵥ Y *ᵥ v := by
  intro v
  set T := (1 + M) * (1 - M)⁻¹ with hT
  set Gi := (1 - M)⁻¹
  have hs := aux_lcb_stein M Y W hM hY
  have hs' : T.transpose * Y * T = Y - (2 : ℝ) • (Gi.transpose * W * Gi) := by
    rw [← hs]; abel
  have hq : ∀ u, (T *ᵥ u) ⬝ᵥ Y *ᵥ (T *ᵥ u) ≤ u ⬝ᵥ Y *ᵥ u := by
    intro u
    rw [← aux_lcb_quad, hs', Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, aux_lcb_quad]
    have := hW (Gi *ᵥ u)
    simp only [smul_eq_mul]
    linarith
  let q : ℕ → ℝ := fun k => (T ^ k *ᵥ v) ⬝ᵥ Y *ᵥ (T ^ k *ᵥ v)
  have hanti : Antitone q := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [q]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hq _
  have htend := aux_lcb_pow_tendsto T (aux_lcb_T_spec M hM)
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => (A *ᵥ v) ⬝ᵥ Y *ᵥ (A *ᵥ v)) := by
    fun_prop
  have h1 := (hc.tendsto 0).comp htend
  simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, dotProduct_zero] at h1
  have := hanti.le_of_tendsto h1 0
  simpa [q] using this

lemma aux_lcb_lyap_symm {n : ℕ} (M Y W : Matrix (Fin n) (Fin n) ℝ) (hM : IsHurwitz M)
    (hW : W.transpose = W) (hY : M.transpose * Y + Y * M + W = 0) : Y.transpose = Y := by
  have hY' : M.transpose * Y.transpose + Y.transpose * M + W = 0 := by
    have := congrArg Matrix.transpose hY
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hW, Matrix.transpose_zero] at this
    rw [← this]; abel
  have := aux_lcb_lyap_unique M (Y.transpose - Y) hM (by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc _ = (M.transpose * Y.transpose + Y.transpose * M + W)
          - (M.transpose * Y + Y * M + W) := by abel
      _ = 0 := by rw [hY, hY', sub_zero])
  exact sub_eq_zero.mp this


theorem aux_lcb_decomp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ Matrix.trace B = ∑ i, c i ∧
      Matrix.trace (A * B) = ∑ i, hA.eigenvalues i * c i := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set C := star U * B * U with hC
  have hCpsd : C.PosSemidef := by
    have := hB.conjTranspose_mul_mul_same U
    simpa [hC, Matrix.star_eq_conjTranspose] using this
  refine ⟨fun i => C i i, fun i => hCpsd.diag_nonneg, ?_, ?_⟩
  · have h1 : Matrix.trace C = Matrix.trace B := by
      rw [hC, Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    rw [← h1]
    rfl
  · have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hD : (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix (Fin n) (Fin n) ℝ)
        = Matrix.diagonal hA.eigenvalues := by
      congr 1
    rw [hD] at hspec
    have : Matrix.trace (A * B) = Matrix.trace (Matrix.diagonal hA.eigenvalues * C) := by
      conv_lhs => rw [hspec]
      rw [hC]
      simp only [← hU]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [this, Matrix.trace]
    simp [Matrix.diagonal_mul]


/-! ### Flow `lamMin` / `lamMax` facts -/

lemma lamMin_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    lamMin A = ⨅ i, hA.eigenvalues i := by
  unfold lamMin; rw [dif_pos hA]

lemma lamMax_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    lamMax A = ⨆ i, hA.eigenvalues i := by
  unfold lamMax; rw [dif_pos hA]

lemma lamMin_le_eig {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) (i : Fin k) :
    lamMin A ≤ hA.eigenvalues i := by
  rw [lamMin_eq A hA]; exact ciInf_le (Set.finite_range _).bddBelow i

lemma eig_le_lamMax {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) (i : Fin k) :
    hA.eigenvalues i ≤ lamMax A := by
  rw [lamMax_eq A hA]; exact le_ciSup (Set.finite_range _).bddAbove i

lemma exists_eig_eq_lamMin {k : ℕ} (hk : 0 < k) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.IsHermitian) : ∃ i, hA.eigenvalues i = lamMin A := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [lamMin_eq A hA]; exact exists_eq_ciInf_of_finite

/-- Rayleigh lower bound with the Flow `lamMin`. -/
lemma lamMin_le_trace {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    lamMin A * Matrix.trace B ≤ Matrix.trace (A * B) := by
  obtain ⟨c, hc0, htr, hAB⟩ := aux_lcb_decomp A B hA hB
  rw [htr, hAB, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (lamMin_le_eig A hA i) (hc0 i)

lemma trace_le_lamMax {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    Matrix.trace (A * B) ≤ lamMax A * Matrix.trace B := by
  obtain ⟨c, hc0, htr, hAB⟩ := aux_lcb_decomp A B hA hB
  rw [htr, hAB, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (eig_le_lamMax A hA i) (hc0 i)

lemma quad_ge_lamMin {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    (v : Fin k → ℝ) : lamMin A * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  have h := lamMin_le_trace A (Matrix.vecMulVec v v) hA
    (by simpa using Matrix.posSemidef_vecMulVec_self_star v)
  rw [Matrix.trace_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm (A *ᵥ v) v] at h
  exact h

lemma quad_le_lamMax {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian)
    (v : Fin k → ℝ) : v ⬝ᵥ A *ᵥ v ≤ lamMax A * (v ⬝ᵥ v) := by
  have h := trace_le_lamMax A (Matrix.vecMulVec v v) hA
    (by simpa using Matrix.posSemidef_vecMulVec_self_star v)
  rw [Matrix.trace_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm (A *ᵥ v) v] at h
  exact h

lemma lamMin_nonneg_of_psd {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) :
    0 ≤ lamMin A := by
  rw [lamMin_eq A hA.isHermitian]
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · simp [Real.iInf_of_isEmpty]
  · exact le_ciInf fun i => hA.eigenvalues_nonneg i

lemma lamMin_pos_of_posDef {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (hk : 0 < k) :
    0 < lamMin A := by
  obtain ⟨i, hi⟩ := exists_eig_eq_lamMin hk A hA.isHermitian
  rw [← hi]; exact hA.eigenvalues_pos i

/-! ### Euclidean length of vectors and the spectral norm -/

/-- Euclidean length `√(u ⬝ u)`. -/
noncomputable def vn {p : ℕ} (u : Fin p → ℝ) : ℝ := Real.sqrt (u ⬝ᵥ u)

lemma dot_self_nonneg {p : ℕ} (a : Fin p → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

lemma vn_eq_norm {p : ℕ} (u : Fin p → ℝ) :
    vn u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin p))‖ := by
  rw [EuclideanSpace.norm_eq, vn]
  congr 1
  simp [dotProduct, sq]

lemma vn_sub_le {p : ℕ} (u w : Fin p → ℝ) : vn (u - w) ≤ vn u + vn w := by
  rw [vn_eq_norm, vn_eq_norm, vn_eq_norm]
  have : (WithLp.toLp 2 (u - w) : EuclideanSpace ℝ (Fin p)) =
      WithLp.toLp 2 u - WithLp.toLp 2 w := rfl
  rw [this]; exact norm_sub_le _ _

lemma cs_vn {p : ℕ} (a b : Fin p → ℝ) : |a ⬝ᵥ b| ≤ vn a * vn b := by
  unfold vn
  rw [← Real.sqrt_mul (dot_self_nonneg a)]
  apply Real.abs_le_sqrt
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [dotProduct, sq] using h

lemma specNorm_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ specNorm M :=
  Real.sqrt_nonneg _

lemma isHermitian_transpose_mul_self {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Mᵀ * M).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self M

/-- `‖M v‖ ≤ ‖M‖ ‖v‖` for the spectral norm `‖M‖ = √(λ_max(MᵀM))`. -/
lemma vn_mulVec_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) :
    vn (M *ᵥ v) ≤ specNorm M * vn v := by
  unfold vn specNorm
  have hq := quad_le_lamMax (Mᵀ * M) (isHermitian_transpose_mul_self M) v
  have he : v ⬝ᵥ (Mᵀ * M) *ᵥ v = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [he] at hq
  rw [← Real.sqrt_mul' _ (dot_self_nonneg v)]
  exact Real.sqrt_le_sqrt hq

lemma specNorm_pos {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (hM : M ≠ 0) : 0 < specNorm M := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h; push Not at h; exact hM (Matrix.ext h)
  set v : Fin q → ℝ := Pi.single j 1
  have hMv : (M *ᵥ v) i = M i j := by simp [v, Matrix.mulVec_single]
  have hpos : 0 < (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    have : M i j * M i j ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [← hMv]
      exact Finset.single_le_sum (f := fun k => (M *ᵥ v) k * (M *ᵥ v) k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    have := mul_self_pos.mpr hij; linarith
  have hq := quad_le_lamMax (Mᵀ * M) (isHermitian_transpose_mul_self M) v
  have he : v ⬝ᵥ (Mᵀ * M) *ᵥ v = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [he] at hq
  have hvv : v ⬝ᵥ v = 1 := by simp [v]
  rw [hvv, mul_one] at hq
  exact Real.sqrt_pos.mpr (by linarith)

lemma vn_mulVec_le_frob {p q : ℕ} (K : Matrix (Fin p) (Fin q) ℝ) (w : Fin q → ℝ) :
    vn (K *ᵥ w) ≤ frobNorm K * vn w := by
  unfold frobNorm vn
  have hnn : 0 ≤ ∑ i, ∑ j, K i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (K i j)
  rw [← Real.sqrt_mul hnn]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  unfold dotProduct
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => K i j) w
  simp only [Matrix.mulVec, dotProduct] at h ⊢
  rw [← sq]
  convert h using 2
  simp [sq]

lemma frob_sq_eq_trace {p q : ℕ} (K : Matrix (Fin p) (Fin q) ℝ) :
    frobNorm K ^ 2 = Matrix.trace (K * Kᵀ) := by
  unfold frobNorm
  have hnn : 0 ≤ ∑ i, ∑ j, K i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (K i j)
  rw [Real.sq_sqrt hnn]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

end YLib

namespace YLib
open Matrix FatkhullinPolyak.Flow

theorem trace_duality {n : ℕ} (M X Y U V : Matrix (Fin n) (Fin n) ℝ)
    (hX : Mᵀ * X + X * M + U = 0) (hY : M * Y + Y * Mᵀ + V = 0) :
    trace (X * V) = trace (U * Y) := by
  have hx : Mᵀ * X + X * M = -U := eq_neg_of_add_eq_zero_left hX
  have hy : M * Y + Y * Mᵀ = -V := eq_neg_of_add_eq_zero_left hY
  have ht : trace ((Mᵀ * X + X * M) * Y) = trace (X * (M * Y + Y * Mᵀ)) := by
    simp only [add_mul, mul_add, trace_add, ← mul_assoc]
    rw [← trace_mul_cycle X Y Mᵀ]
    exact add_comm _ _
  rw [hx, hy, neg_mul, mul_neg, trace_neg, trace_neg] at ht
  linarith

theorem alg (σ ρ a b k f f0 y : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 < b)
    (hk : 0 ≤ k) (hy : 0 ≤ y) (hf : f ≤ f0) (h1 : σ ≤ 2 * y * (a + b * k))
    (h2 : ρ * y * k ^ 2 ≤ f) :
    σ ≤ 4 * (a + b ^ 2 * f0 / (σ * ρ)) * y := by
  set P := σ * ρ with hP
  have hPpos : 0 < P := mul_pos hσ hρ
  have hf0 : 0 ≤ f := le_trans (by positivity) h2
  have hq : P * k ^ 2 ≤ 2 * f * (a + b * k) := by
    have e1 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ ρ * k ^ 2)
    have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * (a + b * k))
    nlinarith
  have hbk : P * (b * k) ≤ 2 * b ^ 2 * f + a * P := by
    by_contra hc
    push Not at hc
    have hw : 0 < P * (b * k) - 2 * b ^ 2 * f := by nlinarith [mul_nonneg ha hPpos.le]
    have : (P * (b * k)) * (P * (b * k) - 2 * b ^ 2 * f) > (2 * b ^ 2 * f + a * P) * (a * P) := by
      nlinarith [mul_nonneg ha hPpos.le, mul_nonneg hf0 (sq_nonneg b)]
    have h3 : b ^ 2 * P * (P * k ^ 2) ≤ b ^ 2 * P * (2 * f * (a + b * k)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith [mul_nonneg ha hPpos.le, mul_nonneg hf0 (sq_nonneg b)]
  have hbk' : b * k ≤ 2 * (b ^ 2 * f0 / P) + a := by
    have : b * k ≤ (2 * b ^ 2 * f + a * P) / P := by
      rw [le_div_iff₀ hPpos]; linarith
    have h4 : (2 * b ^ 2 * f + a * P) / P = 2 * (b ^ 2 * f / P) + a := by
      field_simp
    have h5 : b ^ 2 * f / P ≤ b ^ 2 * f0 / P := by
      apply div_le_div_of_nonneg_right _ hPpos.le
      exact mul_le_mul_of_nonneg_left hf (sq_nonneg b)
    linarith
  nlinarith

end YLib

open Matrix FatkhullinPolyak.Flow YLib

theorem solution {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (K : Matrix (Fin m) (Fin n) ℝ) (hK : K ∈ sublevel A B C Q R Sig K₀) :
    (lyapY A B C Sig K).PosDef ∧
      lamMin Sig ≤
        4 * (specNorm A + specNorm B ^ 2 * cost A B C Q R Sig K₀ / (lamMin Sig * lamMin R)) *
          lamMin (lyapY A B C Sig K) := by
  subst hC
  obtain ⟨hKS, hKf⟩ := hK
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim _ _) hB
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (Subsingleton.elim _ _) hB
    · exact h
  have hT : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ), P.IsHermitian → Pᵀ = P := by
    intro k P hP
    have := hP.eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hSigT := hT Sig hSig.isHermitian
  set M := closedLoop A B 1 K with hM
  have hMH : IsHurwitz M := hKS
  have hMT : IsHurwitz Mᵀ := aux_lcb_hurwitz_transpose M hMH
  -- the Lyapunov solution Y
  have hYeu : ∃! Y : Matrix (Fin n) (Fin n) ℝ, M * Y + Y * Mᵀ + Sig = 0 := by
    have := aux_lcb_lyap_exists_unique Mᵀ Sig hMT
    simpa only [transpose_transpose] using this
  have hYeq : M * lyapY A B 1 Sig K + lyapY A B 1 Sig K * Mᵀ + Sig = 0 := by
    classical
    unfold lyapY; rw [dif_pos hYeu]; exact hYeu.exists.choose_spec
  set Y := lyapY A B 1 Sig K with hY
  have hYeq' : Mᵀᵀ * Y + Y * Mᵀ + Sig = 0 := by rw [transpose_transpose]; exact hYeq
  have hYT : Yᵀ = Y := aux_lcb_lyap_symm Mᵀ Y Sig hMT hSigT hYeq'
  have hYH : Y.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hYT
  have hquad := aux_lcb_lyap_psd Mᵀ Y Sig hMT
    (fun v => by simpa using hSig.posSemidef.dotProduct_mulVec_nonneg v) hYeq'
  have hYpsd : Y.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hYH (fun x => by simpa using hquad x)
  -- the Lyapunov solution X and the cost
  have hXeu : ∃! X : Matrix (Fin n) (Fin n) ℝ,
      Mᵀ * X + X * M + (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Kᵀ * R * K * 1 + Q = 0 := by
    have := aux_lcb_lyap_exists_unique M ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Kᵀ * R * K * 1 + Q) hMH
    simpa only [add_assoc] using this
  have hXeq : Mᵀ * lyapX A B 1 Q R K + lyapX A B 1 Q R K * M +
      ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Kᵀ * R * K * 1 + Q) = 0 := by
    classical
    rw [← add_assoc]
    unfold lyapX; rw [dif_pos hXeu]; exact hXeu.exists.choose_spec
  have hcost : cost A B 1 Q R Sig K = trace (Kᵀ * R * K * Y) + trace (Q * Y) := by
    unfold cost
    rw [trace_duality M _ Y _ Sig hXeq hYeq]
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, add_mul, trace_add]
  -- lower bound on the cost
  set y := lamMin Y with hy
  have hy0 : 0 ≤ y := lamMin_nonneg_of_psd Y hYpsd
  set k := frobNorm K with hk
  set ρ := lamMin R with hρ
  set σ := lamMin Sig with hσ
  have hρ0 : 0 < ρ := lamMin_pos_of_posDef R hR hm
  have hσ0 : 0 < σ := lamMin_pos_of_posDef Sig hSig hn
  have hKRK : (Kᵀ * R * K).PosSemidef := by
    have := hR.posSemidef.conjTranspose_mul_mul_same K
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hKK : (K * Kᵀ).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose K
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hQY : 0 ≤ trace (Q * Y) := by
    have := lamMin_le_trace Q Y hQ.isHermitian hYpsd
    have h1 := lamMin_nonneg_of_psd Q hQ.posSemidef
    have h2 := hYpsd.trace_nonneg
    nlinarith
  have hKRKY : y * (ρ * k ^ 2) ≤ trace (Kᵀ * R * K * Y) := by
    have h1 := lamMin_le_trace Y (Kᵀ * R * K) hYH hKRK
    have h2 := lamMin_le_trace R (K * Kᵀ) hR.isHermitian hKK
    have e1 : trace (Kᵀ * R * K * Y) = trace (Y * (Kᵀ * R * K)) := trace_mul_comm _ _
    have e2 : trace (Kᵀ * R * K) = trace (R * (K * Kᵀ)) := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [e1]
    rw [e2] at h1
    rw [← frob_sq_eq_trace] at h2
    calc y * (ρ * k ^ 2) ≤ y * trace (R * (K * Kᵀ)) := mul_le_mul_of_nonneg_left h2 hy0
      _ ≤ _ := h1
  have hfK : ρ * y * k ^ 2 ≤ cost A B 1 Q R Sig K := by
    rw [hcost]; nlinarith
  -- the eigenvector inequality
  obtain ⟨i0, hi0⟩ := exists_eig_eq_lamMin hn Y hYH
  set v : Fin n → ℝ := ⇑(hYH.eigenvectorBasis i0) with hv
  have hYv : Y *ᵥ v = y • v := by rw [hv, hYH.mulVec_eigenvectorBasis i0, hi0]
  have hvn : vn v = 1 := by
    rw [vn_eq_norm, hv]
    simpa using hYH.eigenvectorBasis.orthonormal.1 i0
  have hvv : v ⬝ᵥ v = 1 := by
    have h := hvn; unfold vn at h
    have := Real.sq_sqrt (dot_self_nonneg v); rw [h] at this; linarith
  have hsig_quad : σ ≤ v ⬝ᵥ Sig *ᵥ v := by
    have := quad_ge_lamMin Sig hSig.isHermitian v; rw [hvv, mul_one] at this; exact this
  have hkey : v ⬝ᵥ Sig *ᵥ v = -(2 * y * (v ⬝ᵥ M *ᵥ v)) := by
    have hS : Sig = -(M * Y + Y * Mᵀ) := eq_neg_of_add_eq_zero_right hYeq
    have e1 : v ⬝ᵥ (M * Y) *ᵥ v = y * (v ⬝ᵥ M *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hYv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have e2 : v ⬝ᵥ (Y * Mᵀ) *ᵥ v = y * (v ⬝ᵥ M *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hYT, hYv,
        smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose, dotProduct_comm v (v ᵥ* M),
        ← Matrix.dotProduct_mulVec]
    rw [hS, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add, e1, e2]
    ring
  have hMv : vn (M *ᵥ v) ≤ specNorm A + specNorm B * k := by
    have hMe : M *ᵥ v = A *ᵥ v - B *ᵥ (K *ᵥ v) := by
      rw [hM]; simp [closedLoop, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rw [hMe]
    have h1 := vn_sub_le (A *ᵥ v) (B *ᵥ (K *ᵥ v))
    have h2 := vn_mulVec_le A v
    have h3 := vn_mulVec_le B (K *ᵥ v)
    have h4 := vn_mulVec_le_frob K v
    rw [hvn] at h2 h4
    have h5 := specNorm_nonneg B
    nlinarith
  have h1 : σ ≤ 2 * y * (specNorm A + specNorm B * k) := by
    have hcs := cs_vn v (M *ᵥ v)
    rw [hvn, one_mul] at hcs
    have : -(v ⬝ᵥ M *ᵥ v) ≤ specNorm A + specNorm B * k := by
      have := neg_le_abs (v ⬝ᵥ M *ᵥ v); linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * y)
    linarith
  have hmain := alg σ ρ (specNorm A) (specNorm B) k (cost A B 1 Q R Sig K)
    (cost A B 1 Q R Sig K₀) y hσ0 hρ0 (specNorm_nonneg A) (specNorm_pos B hB)
    (Real.sqrt_nonneg _) hy0 hKf h1 hfK
  refine ⟨?_, hmain⟩
  -- positive definiteness
  have hD : 0 ≤ specNorm A + specNorm B ^ 2 * cost A B 1 Q R Sig K₀ / (σ * ρ) := by
    have hf0 : 0 ≤ cost A B 1 Q R Sig K₀ := le_trans (le_trans (by positivity) hfK) hKf
    have := specNorm_nonneg A
    positivity
  have hypos : 0 < y := by
    by_contra hc; push Not at hc
    have : 4 * (specNorm A + specNorm B ^ 2 * cost A B 1 Q R Sig K₀ / (σ * ρ)) * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hYH (fun x hx => ?_)
  have h := quad_ge_lamMin Y hYH x
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    have : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (f := fun k => x k * x k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have := mul_self_pos.mpr hi; linarith
  simp only [star_trivial]
  nlinarith
