-- Prove2me | solution 1 for HamSimLCU.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T00:48:54.265142+00:00
-- url     : https://prove2.me/submissions/04ebfab5-0c05-4138-aa89-d71b9598a79f

import Mathlib
import Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits

open HamSimLCU

/-!
# Theorem 13 (arXiv:1202.5822v1, p. 15), corrected

A circuit of the form of Figure 3 (ancilla `ℂ^{k+1}` prepared by a unitary `A`, select-`U`, a
unitary `B`, success on outcome `0`) that implements `V = ∑_{q=0}^{k} C_q U_q`
(`B_{0,q} A_{q,0} = K C_q` for all `q`, with `K > 0`) fails with probability at least
`1 − (|∑_q C_q| / ∑_q |C_q| + ∆)²` whenever `‖U_q − U_0‖ ≤ ∆` for all `q`. When all `U_q` are
equal (`∆ = 0`) this is the printed bound `4κ/(κ+1)²`.

The printed claim (failure `≥ 4κ/(κ+1)²` for all unitaries) is false: `k = 1`, `C = (1, −1)`,
`U_1 = −U_0`, `A` the Hadamard matrix and `B = [[1/√2, −1/√2], [1/√2, 1/√2]]` give `K = 1/2`
and success probability `1`, while `4κ/(κ+1)² = 1`.
-/


open Matrix

section Ham13Aux

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ham13_vnorm_eq (ψ : ι → ℂ) :
    vnorm ψ = ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [vnorm]

lemma ham13_vnorm_nonneg (ψ : ι → ℂ) : 0 ≤ vnorm ψ := by
  unfold vnorm; exact Real.sqrt_nonneg _

lemma ham13_vnorm_sq (v : ι → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vnorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma ham13_vnorm_one {ψ : ι → ℂ} (hψ : SparseHamSim.IsUnitVec ψ) : vnorm ψ = 1 := by
  have h := ham13_vnorm_sq ψ
  have hψ' : star ψ ⬝ᵥ ψ = 1 := hψ
  rw [hψ', Complex.one_re] at h
  exact (pow_left_inj₀ (ham13_vnorm_nonneg ψ) zero_le_one two_ne_zero).mp (by rw [h]; norm_num)

lemma ham13_vnorm_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ) :
    vnorm (U *ᵥ ψ) = vnorm ψ := by
  have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hv : star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h1 := ham13_vnorm_sq (U *ᵥ ψ)
  have h2 := ham13_vnorm_sq ψ
  rw [hv] at h1
  exact (pow_left_inj₀ (ham13_vnorm_nonneg _) (ham13_vnorm_nonneg ψ) two_ne_zero).mp (by rw [h1, h2])

lemma ham13_vnorm_add_le (x y : ι → ℂ) : vnorm (x + y) ≤ vnorm x + vnorm y := by
  rw [ham13_vnorm_eq, ham13_vnorm_eq, ham13_vnorm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma ham13_vnorm_smul (r : ℂ) (x : ι → ℂ) : vnorm (r • x) = ‖r‖ * vnorm x := by
  rw [ham13_vnorm_eq, ham13_vnorm_eq, WithLp.toLp_smul, norm_smul]

lemma ham13_vnorm_sum_le {β : Type*} (s : Finset β) (f : β → ι → ℂ) :
    vnorm (∑ b ∈ s, f b) ≤ ∑ b ∈ s, vnorm (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vnorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ham13_vnorm_add_le _ _).trans (by linarith)

lemma ham13_vnorm_mulVec_le (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    vnorm (M *ᵥ ψ) ≤ SparseHamSim.opNorm M * vnorm ψ := by
  rw [ham13_vnorm_eq, ham13_vnorm_eq, ← Matrix.toEuclideanCLM_toLp]
  unfold SparseHamSim.opNorm
  exact (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm _

lemma ham13_block_mulVec {k : ℕ} (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (U : Fin (k + 1) → Matrix ι ι ℂ) (ψ : ι → ℂ) :
    block (fig3Circuit A B U) 0 0 *ᵥ ψ = ∑ m, (B 0 m * A m 0) • (U m *ᵥ ψ) := by
  funext i
  simp [block, fig3Circuit, selectU, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => by ring

lemma ham13_sigma_sum {k : ℕ} (C : Fin (k + 1) → ℝ) :
    ∑ q, C q = sigmaPlus C - sigmaMinus C := by
  unfold sigmaPlus sigmaMinus
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (C q) 0 with h | h | h
  · simp [h, not_lt.mpr h.le, abs_of_neg h]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

lemma ham13_sigma_abs_sum {k : ℕ} (C : Fin (k + 1) → ℝ) :
    ∑ q, |C q| = sigmaPlus C + sigmaMinus C := by
  unfold sigmaPlus sigmaMinus
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy (C q) 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le, abs_of_pos h]

lemma ham13_sigmaPlus_nonneg {k : ℕ} (C : Fin (k + 1) → ℝ) : 0 ≤ sigmaPlus C := by
  unfold sigmaPlus
  exact Finset.sum_nonneg fun q hq => le_of_lt (Finset.mem_filter.mp hq).2

lemma ham13_sigmaMinus_nonneg {k : ℕ} (C : Fin (k + 1) → ℝ) : 0 ≤ sigmaMinus C := by
  unfold sigmaMinus
  exact Finset.sum_nonneg fun q _ => abs_nonneg _

lemma ham13_sum_sq_star_mul {β : Type*} (s : Finset β) (v : β → ℂ)
    (h : ∑ m ∈ s, v m * star (v m) = 1) : ∑ m ∈ s, ‖v m‖ ^ 2 = 1 := by
  have h' : ((∑ m ∈ s, ‖v m‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    exact Finset.sum_congr rfl fun m _ => by rw [RCLike.star_def, Complex.mul_conj']
  exact_mod_cast h'

lemma ham13_sum_sq_star_mul' {β : Type*} (s : Finset β) (v : β → ℂ)
    (h : ∑ m ∈ s, star (v m) * v m = 1) : ∑ m ∈ s, ‖v m‖ ^ 2 = 1 := by
  have h' : ((∑ m ∈ s, ‖v m‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    exact Finset.sum_congr rfl fun m _ => by rw [RCLike.star_def, Complex.conj_mul']
  exact_mod_cast h'

end Ham13Aux


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (C : Fin (k + 1) → ℝ)
    (U : Fin (k + 1) → Matrix ι ι ℂ) (hU : ∀ q, U q ∈ Matrix.unitaryGroup ι ℂ)
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin (k + 1)) ℂ) (K : ℝ) (hK : 0 < K)
    (hAB : ∀ q, B 0 q * A q 0 = (K : ℂ) * (C q : ℂ)) (Δ : ℝ)
    (hΔ : ∀ q, SparseHamSim.opNorm (U q - U 0) ≤ Δ) (ψ : ι → ℂ) (hψ : SparseHamSim.IsUnitVec ψ) :
    1 - (|∑ q, C q| / ∑ q, |C q| + Δ) ^ 2 ≤ 1 - fig3SuccessProb A B U ψ ∧
    ((∀ q, U q = U 0) → 4 * kappa C / (kappa C + 1) ^ 2 ≤ 1 - fig3SuccessProb A B U ψ) := by
  classical
  have hΔ0 : 0 ≤ Δ := by
    have h0 : 0 ≤ SparseHamSim.opNorm (U 0 - U 0) := by
      unfold SparseHamSim.opNorm; exact norm_nonneg _
    linarith [hΔ 0]
  have hv1 : vnorm ψ = 1 := ham13_vnorm_one hψ
  have hBu : B * star B = 1 := Matrix.mem_unitaryGroup_iff.mp hB
  have hAu : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hBsum : ∑ m, ‖B 0 m‖ ^ 2 = 1 := by
    apply ham13_sum_sq_star_mul Finset.univ
    have := congrFun (congrFun hBu 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  have hAsum : ∑ m, ‖A m 0‖ ^ 2 = 1 := by
    apply ham13_sum_sq_star_mul' Finset.univ
    have := congrFun (congrFun hAu 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  have hCS : ∑ m, ‖B 0 m‖ * ‖A m 0‖ ≤ 1 := by
    have h : (∑ m, ‖B 0 m‖ * ‖A m 0‖) ^ 2 ≤ (∑ m, ‖B 0 m‖ ^ 2) * (∑ m, ‖A m 0‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [hBsum, hAsum, one_mul] at h
    have h0 : 0 ≤ ∑ m, ‖B 0 m‖ * ‖A m 0‖ :=
      Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hcK : ∀ m, ‖B 0 m‖ * ‖A m 0‖ = K * |C m| := by
    intro m
    rw [← norm_mul, hAB m, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hK]
  have hSnn : 0 ≤ ∑ q, |C q| := Finset.sum_nonneg fun q _ => abs_nonneg _
  have hKS : K * ∑ q, |C q| ≤ 1 := by
    rw [Finset.mul_sum]
    calc ∑ q, K * |C q| = ∑ q, ‖B 0 q‖ * ‖A q 0‖ :=
          Finset.sum_congr rfl fun q _ => (hcK q).symm
      _ ≤ 1 := hCS
  have hDS : |∑ q, C q| ≤ ∑ q, |C q| := Finset.abs_sum_le_sum_abs _ _
  have hKD : K * |∑ q, C q| ≤ |∑ q, C q| / ∑ q, |C q| := by
    rcases eq_or_lt_of_le hSnn with hS0 | hSpos
    · have h0 : |∑ q, C q| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      rw [← hS0, div_zero, h0, mul_zero]
    · rw [le_div_iff₀ hSpos]
      nlinarith [mul_le_mul_of_nonneg_left hKS (abs_nonneg (∑ q, C q))]
  have hsumc : ∑ m, (K : ℂ) * (C m : ℂ) = (K : ℂ) * ((∑ q, C q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
  have hnKD : ‖(K : ℂ) * ((∑ q, C q : ℝ) : ℂ)‖ = K * |∑ q, C q| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hK]
  have hcsum : ∑ m, ‖(K : ℂ) * (C m : ℂ)‖ = K * ∑ q, |C q| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hK]
  have hsplit : ∑ m, ((K : ℂ) * (C m : ℂ)) • (U m *ᵥ ψ)
      = ((K : ℂ) * ((∑ q, C q : ℝ) : ℂ)) • (U 0 *ᵥ ψ)
        + ∑ m, ((K : ℂ) * (C m : ℂ)) • ((U m - U 0) *ᵥ ψ) := by
    have h1 : ∀ m, ((K : ℂ) * (C m : ℂ)) • (U m *ᵥ ψ)
        = ((K : ℂ) * (C m : ℂ)) • (U 0 *ᵥ ψ) + ((K : ℂ) * (C m : ℂ)) • ((U m - U 0) *ᵥ ψ) := by
      intro m
      rw [← smul_add, Matrix.sub_mulVec, add_sub_cancel]
    rw [Finset.sum_congr rfl (fun m _ => h1 m), Finset.sum_add_distrib, ← Finset.sum_smul, hsumc]
  have hw : ∀ m, vnorm ((U m - U 0) *ᵥ ψ) ≤ Δ := fun m =>
    (ham13_vnorm_mulVec_le _ _).trans (by rw [hv1, mul_one]; exact hΔ m)
  have hbound : vnorm (∑ m, ((K : ℂ) * (C m : ℂ)) • (U m *ᵥ ψ))
      ≤ |∑ q, C q| / ∑ q, |C q| + Δ := by
    rw [hsplit]
    refine (ham13_vnorm_add_le _ _).trans ?_
    have h1 : vnorm (((K : ℂ) * ((∑ q, C q : ℝ) : ℂ)) • (U 0 *ᵥ ψ)) = K * |∑ q, C q| := by
      rw [ham13_vnorm_smul, ham13_vnorm_unitary (hU 0), hv1, mul_one, hnKD]
    have h2 : vnorm (∑ m, ((K : ℂ) * (C m : ℂ)) • ((U m - U 0) *ᵥ ψ))
        ≤ (∑ m, ‖(K : ℂ) * (C m : ℂ)‖) * Δ := by
      calc vnorm (∑ m, ((K : ℂ) * (C m : ℂ)) • ((U m - U 0) *ᵥ ψ))
          ≤ ∑ m, vnorm (((K : ℂ) * (C m : ℂ)) • ((U m - U 0) *ᵥ ψ)) := ham13_vnorm_sum_le _ _
        _ = ∑ m, ‖(K : ℂ) * (C m : ℂ)‖ * vnorm ((U m - U 0) *ᵥ ψ) :=
          Finset.sum_congr rfl fun m _ => ham13_vnorm_smul _ _
        _ ≤ ∑ m, ‖(K : ℂ) * (C m : ℂ)‖ * Δ :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hw m) (norm_nonneg _)
        _ = (∑ m, ‖(K : ℂ) * (C m : ℂ)‖) * Δ := (Finset.sum_mul _ _ _).symm
    rw [hcsum] at h2
    have h3 : (K * ∑ q, |C q|) * Δ ≤ Δ := mul_le_of_le_one_left hΔ0 hKS
    linarith
  have hX : fig3SuccessProb A B U ψ
      = vnorm (∑ m, ((K : ℂ) * (C m : ℂ)) • (U m *ᵥ ψ)) ^ 2 := by
    unfold fig3SuccessProb
    rw [ham13_block_mulVec]
    simp only [hAB]
  have hsigD := ham13_sigma_sum C
  have hsigS := ham13_sigma_abs_sum C
  have hMnn := ham13_sigmaMinus_nonneg C
  constructor
  · rw [hX]
    have hR : 0 ≤ |∑ q, C q| / ∑ q, |C q| + Δ :=
      add_nonneg (div_nonneg (abs_nonneg _) hSnn) hΔ0
    have := pow_le_pow_left₀ (ham13_vnorm_nonneg _) hbound 2
    linarith
  · intro hall
    have hsame : ∑ m, ((K : ℂ) * (C m : ℂ)) • (U m *ᵥ ψ)
        = ∑ m, ((K : ℂ) * (C m : ℂ)) • (U 0 *ᵥ ψ) :=
      Finset.sum_congr rfl fun m _ => by rw [hall m]
    have hXeq : vnorm (∑ m, ((K : ℂ) * (C m : ℂ)) • (U m *ᵥ ψ)) = K * |∑ q, C q| := by
      rw [hsame, ← Finset.sum_smul, hsumc, ham13_vnorm_smul, ham13_vnorm_unitary (hU 0), hv1,
        mul_one, hnKD]
    rw [hX, hXeq]
    rcases eq_or_lt_of_le hMnn with hM0 | hMpos
    · have hκ : kappa C = 0 := by
        unfold kappa; rw [← hM0, div_zero]
      rw [hκ]
      have h5 : K * |∑ q, C q| ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hDS hK.le) hKS
      have h6 : 0 ≤ K * |∑ q, C q| := mul_nonneg hK.le (abs_nonneg _)
      nlinarith
    · have hκ : 4 * kappa C / (kappa C + 1) ^ 2 = 1 - (|∑ q, C q| / ∑ q, |C q|) ^ 2 := by
        have hPM : sigmaPlus C + sigmaMinus C ≠ 0 := by
          have := ham13_sigmaPlus_nonneg C
          linarith
        have hM : sigmaMinus C ≠ 0 := hMpos.ne'
        unfold kappa
        rw [div_pow, sq_abs, hsigD, hsigS]
        field_simp
        ring
      rw [hκ]
      have h7 : (K * |∑ q, C q|) ^ 2 ≤ (|∑ q, C q| / ∑ q, |C q|) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hK.le (abs_nonneg _)) hKD 2
      linarith
