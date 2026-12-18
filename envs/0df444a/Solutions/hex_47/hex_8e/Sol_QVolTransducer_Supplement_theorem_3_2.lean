-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:13:57.955508+00:00
-- url     : https://prove2.me/submissions/d5592e30-029c-434f-b436-4f8080017497

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_63.hex_b0.Def_QVolTransducer_ampState
import Definitions.hex_eb.hex_ad.Def_QVolTransducer_Supplement_IsBiAdvSolution

set_option autoImplicit false

open QVolTransducer QVolTransducer.Supplement
open QAlgorithms

namespace T32Aux

section Tens

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

lemma memℓp_tens (c : ℕ → ℝ) (hc : Summable fun n => c n ^ 2) (u : W) :
    Memℓp (fun n : ℕ => ((c n : ℝ) : ℂ) • u) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have : (fun n => ‖((c n : ℝ) : ℂ) • u‖ ^ ((2 : ENNReal).toReal)) =
      fun n => ‖u‖ ^ 2 * c n ^ 2 := by
    funext n
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two,
      mul_pow, sq_abs]
    ring
  rw [this]
  exact hc.mul_left _

open Classical in
/-- `u ⊗ c ∈ ℓ²(ℕ, W)` for a square-summable real sequence `c`. -/
noncomputable def tens (c : ℕ → ℝ) (u : W) : lp (fun _ : ℕ => W) 2 :=
  if hc : Summable (fun n => c n ^ 2) then ⟨fun n => ((c n : ℝ) : ℂ) • u, memℓp_tens c hc u⟩
  else 0

lemma inner_tens (c d : ℕ → ℝ) (hc : Summable fun n => c n ^ 2)
    (hd : Summable fun n => d n ^ 2) (u u' : W) :
    inner ℂ (tens c u) (tens d u') = ((∑' n, c n * d n : ℝ) : ℂ) * inner ℂ u u' := by
  rw [tens, tens, dif_pos hc, dif_pos hd, lp.inner_eq_tsum]
  change ∑' n, inner ℂ (((c n : ℝ) : ℂ) • u) (((d n : ℝ) : ℂ) • u') = _
  simp_rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  congr 1
  funext n
  push_cast
  ring

end Tens

section Lift

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

lemma norm_sq_tens (c : ℕ → ℝ) (hc : Summable fun n => c n ^ 2) (u : W) :
    ‖tens c u‖ ^ 2 = (∑' n, c n ^ 2) * ‖u‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_tens c c hc hc, @norm_sq_eq_re_inner ℂ _ _ _ _ u]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  congr 1
  congr 1
  funext n
  ring

/-- The three-component vector `(u₀ ⊗ c₀) ⊕ (u₁ ⊗ c₁) ⊕ (u₂ ⊗ c₂)` in `ℂ^Q ⊗ (ℓ²(ℕ,W))³`. -/
noncomputable def lift3 {Q : Type} (c0 c1 c2 : ℕ → ℝ) (u0 u1 u2 : TensorW Q W) :
    TensorW Q (PiLp 2 (fun _ : Fin 3 => lp (fun _ : ℕ => W) 2)) :=
  WithLp.toLp 2 (fun h => WithLp.toLp 2 (fun k : Fin 3 =>
    ![tens c0 (u0 h), tens c1 (u1 h), tens c2 (u2 h)] k))

lemma advForm_lift3 {Q : Type} [Fintype Q] [DecidableEq Q] (O O' : Matrix Q Q ℂ)
    (c0 c1 c2 d0 d1 d2 : ℕ → ℝ) (hc0 : Summable fun n => c0 n ^ 2)
    (hc1 : Summable fun n => c1 n ^ 2) (hc2 : Summable fun n => c2 n ^ 2)
    (hd0 : Summable fun n => d0 n ^ 2) (hd1 : Summable fun n => d1 n ^ 2)
    (hd2 : Summable fun n => d2 n ^ 2)
    (u0 u1 u2 u0' u1' u2' : TensorW Q W) :
    advForm O O' (lift3 c0 c1 c2 u0 u1 u2) (lift3 d0 d1 d2 u0' u1' u2') =
      ((∑' n, c0 n * d0 n : ℝ) : ℂ) * advForm O O' u0 u0' +
      ((∑' n, c1 n * d1 n : ℝ) : ℂ) * advForm O O' u1 u1' +
      ((∑' n, c2 n * d2 n : ℝ) : ℂ) * advForm O O' u2 u2' := by
  simp only [advForm, lift3, PiLp.toLp_apply, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [inner_tens _ _ hc0 hd0, inner_tens _ _ hc1 hd1, inner_tens _ _ hc2 hd2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro h' _
  ring

lemma norm_sq_lift3 {Q : Type} [Fintype Q] (c0 c1 c2 : ℕ → ℝ) (hc0 : Summable fun n => c0 n ^ 2)
    (hc1 : Summable fun n => c1 n ^ 2) (hc2 : Summable fun n => c2 n ^ 2)
    (u0 u1 u2 : TensorW Q W) :
    ‖lift3 c0 c1 c2 u0 u1 u2‖ ^ 2 = (∑' n, c0 n ^ 2) * ‖u0‖ ^ 2 +
      (∑' n, c1 n ^ 2) * ‖u1‖ ^ 2 + (∑' n, c2 n ^ 2) * ‖u2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ u0, PiLp.norm_sq_eq_of_L2 _ u1,
    PiLp.norm_sq_eq_of_L2 _ u2]
  simp only [lift3, PiLp.toLp_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, norm_sq_tens _ hc0, norm_sq_tens _ hc1, norm_sq_tens _ hc2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

end Lift

/-- The sequence `χ_b(n) = r^n/(b+1)`, `r = (b-1)/(b+1)`, with `⟨χ_b, χ_{b'}⟩ = 1/(2(b+b'))`. -/
noncomputable def chi (b : ℝ) (n : ℕ) : ℝ := ((b - 1) / (b + 1)) ^ n / (b + 1)

lemma abs_ratio_lt_one {b : ℝ} (hb : 0 < b) : |(b - 1) / (b + 1)| < 1 := by
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < b + 1), div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

lemma chi_tsum {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') :
    ∑' n, chi b n * chi b' n = 1 / (2 * (b + b')) := by
  have h : |(b - 1) / (b + 1) * ((b' - 1) / (b' + 1))| < 1 := by
    rw [abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (abs_ratio_lt_one hb)
      (abs_ratio_lt_one hb').le
  have : (fun n => chi b n * chi b' n) =
      fun n => ((b - 1) / (b + 1) * ((b' - 1) / (b' + 1))) ^ n / ((b + 1) * (b' + 1)) := by
    funext n
    simp only [chi]
    rw [mul_pow]
    field_simp
  rw [this, tsum_div_const, tsum_geometric_of_abs_lt_one h]
  have h1 : b + 1 ≠ 0 := by linarith
  have h2 : b' + 1 ≠ 0 := by linarith
  have key : (1 - (b - 1) / (b + 1) * ((b' - 1) / (b' + 1))) * ((b + 1) * (b' + 1)) =
      2 * (b + b') := by
    field_simp
    ring
  rw [← key, one_div, mul_inv, div_eq_mul_inv]

lemma chi_sq_summable {b : ℝ} (hb : 0 < b) : Summable fun n => chi b n ^ 2 := by
  have h := abs_ratio_lt_one hb
  have : (fun n => chi b n ^ 2) = fun n => (((b - 1) / (b + 1)) ^ 2) ^ n / (b + 1) ^ 2 := by
    funext n
    simp only [chi]
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [this]
  apply Summable.div_const
  apply summable_geometric_of_lt_one (sq_nonneg _)
  rw [sq_lt_one_iff_abs_lt_one]
  exact h

lemma chi_tsum_sq {b : ℝ} (hb : 0 < b) : ∑' n, chi b n ^ 2 = 1 / (4 * b) := by
  have := chi_tsum hb hb
  simp only [← sq] at this
  rw [this]
  ring

lemma smul_sq_summable (a : ℝ) {c : ℕ → ℝ} (hc : Summable fun n => c n ^ 2) :
    Summable fun n => (a * c n) ^ 2 := by
  simp only [mul_pow]
  exact hc.mul_left _

/-- `δ = (1/2, 1/2, 0, 0, …)`, with `‖δ‖² = 1/2`. -/
noncomputable def dlt (n : ℕ) : ℝ := if n < 2 then 1 / 2 else 0

lemma dlt_sq_summable : Summable fun n => dlt n ^ 2 := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  simp [dlt, show ¬ n < 2 by omega]

lemma dlt_tsum : ∑' n, dlt n * dlt n = 1 / 2 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [dlt, Finset.sum_range_succ]
    norm_num
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [dlt, show ¬ n < 2 by omega]

lemma dlt_tsum_sq : ∑' n, dlt n ^ 2 = 1 / 2 := by
  simp only [sq]
  exact dlt_tsum

lemma inner_tensorVec_ket {S : Type} [Fintype S] (a b : EuclideanSpace ℂ S) (i j : Fin 2) :
    inner ℂ (tensorVec a (ket i)) (tensorVec b (ket j)) = if i = j then inner ℂ a b else 0 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorVec, ket, PiLp.toLp_apply, EuclideanSpace.single_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

lemma tensorVec_smul {S : Type} (c : ℂ) (a : EuclideanSpace ℂ S) (φ : EuclideanSpace ℂ (Fin 2)) :
    tensorVec (c • a) φ = c • tensorVec a φ := by
  ext p
  simp [tensorVec, mul_assoc]

end T32Aux

theorem solution {S Q W D : Type} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (O : D → Matrix.unitaryGroup Q ℂ) (ψ0 ψ1 : D → EuclideanSpace ℂ S)
    (hnorm : ∀ x, ‖ψ0 x‖ ^ 2 + ‖ψ1 x‖ ^ 2 = 1) (h0 : ∀ x, 0 < ‖ψ0 x‖) (h1 : ∀ x, 0 < ‖ψ1 x‖)
    (vp vm : D × Fin 2 → TensorW Q W)
    (hv : IsBiAdvSolution
      (fun p : D × Fin 2 => ![ampState (ψ0 p.1) (ψ1 p.1), ampPerp (ψ0 p.1) (ψ1 p.1)] p.2)
      (fun p : D × Fin 2 => ![ampState (ψ0 p.1) (ψ1 p.1), -ampPerp (ψ0 p.1) (ψ1 p.1)] p.2)
      (fun p => (O p.1 : Matrix Q Q ℂ)) vp vm) :
    ∃ (W' : Type) (_ : NormedAddCommGroup W') (_ : InnerProductSpace ℂ W') (_ : CompleteSpace W')
      (wp wm : D × Fin 2 → TensorW Q W'),
      IsBiAdvSolution
        (fun p : D × Fin 2 => ![ampState (ψ0 p.1) (ψ1 p.1), ampPerp (ψ0 p.1) (ψ1 p.1)] p.2)
        (fun p : D × Fin 2 =>
          ![tensorVec ((((‖ψ1 p.1‖ : ℝ) : ℂ))⁻¹ • ψ1 p.1) (ket (1 : Fin 2)),
            -tensorVec ((((‖ψ0 p.1‖ : ℝ) : ℂ))⁻¹ • ψ0 p.1) (ket (0 : Fin 2))] p.2)
        (fun p => (O p.1 : Matrix Q Q ℂ)) wp wm ∧
      ∀ x, ∀ s : Bool,
        ‖(if s then wp else wm) (x, 0)‖ ^ 2 =
            ((1 + 2 * ‖ψ1 x‖) * ‖(if s then vp else vm) (x, 0)‖ ^ 2 +
              ‖ψ0 x‖ ^ 2 * ‖(if s then vp else vm) (x, 1)‖ ^ 2) / (4 * ‖ψ1 x‖) ∧
        ((1 + 2 * ‖ψ1 x‖) * ‖(if s then vp else vm) (x, 0)‖ ^ 2 +
              ‖ψ0 x‖ ^ 2 * ‖(if s then vp else vm) (x, 1)‖ ^ 2) / (4 * ‖ψ1 x‖) ≤
            (‖(if s then vp else vm) (x, 0)‖ ^ 2 + ‖(if s then vp else vm) (x, 1)‖ ^ 2) /
              (4 * ‖ψ1 x‖) + ‖(if s then vp else vm) (x, 0)‖ ^ 2 / 2 ∧
        ‖(if s then wp else wm) (x, 1)‖ ^ 2 =
            ((1 + 2 * ‖ψ1 x‖) * ‖(if s then vp else vm) (x, 1)‖ ^ 2 +
              ‖ψ0 x‖ ^ 2 * ‖(if s then vp else vm) (x, 0)‖ ^ 2) / (4 * ‖ψ1 x‖) ∧
        ((1 + 2 * ‖ψ1 x‖) * ‖(if s then vp else vm) (x, 1)‖ ^ 2 +
              ‖ψ0 x‖ ^ 2 * ‖(if s then vp else vm) (x, 0)‖ ^ 2) / (4 * ‖ψ1 x‖) ≤
            (‖(if s then vp else vm) (x, 0)‖ ^ 2 + ‖(if s then vp else vm) (x, 1)‖ ^ 2) /
              (4 * ‖ψ1 x‖) + ‖(if s then vp else vm) (x, 1)‖ ^ 2 / 2 := by

  classical
  have hsA : ∀ x, Summable fun n => T32Aux.chi ‖ψ1 x‖ n ^ 2 := fun x => T32Aux.chi_sq_summable (h1 x)
  have hsB : ∀ x, Summable fun n => (‖ψ0 x‖ * T32Aux.chi ‖ψ1 x‖ n) ^ 2 :=
    fun x => T32Aux.smul_sq_summable _ (hsA x)
  have hsC : ∀ x, Summable fun n => (-‖ψ0 x‖ * T32Aux.chi ‖ψ1 x‖ n) ^ 2 :=
    fun x => T32Aux.smul_sq_summable _ (hsA x)
  have hsD := T32Aux.dlt_sq_summable
  refine ⟨PiLp 2 (fun _ : Fin 3 => lp (fun _ : ℕ => W) 2), inferInstance, inferInstance,
    inferInstance,
    fun p => ![T32Aux.lift3 (T32Aux.chi ‖ψ1 p.1‖) (fun n => ‖ψ0 p.1‖ * T32Aux.chi ‖ψ1 p.1‖ n)
        T32Aux.dlt (vp (p.1, 0)) (vp (p.1, 1)) (vp (p.1, 0)),
      T32Aux.lift3 (T32Aux.chi ‖ψ1 p.1‖) (fun n => -‖ψ0 p.1‖ * T32Aux.chi ‖ψ1 p.1‖ n)
        T32Aux.dlt (vp (p.1, 1)) (vp (p.1, 0)) (vp (p.1, 1))] p.2,
    fun p => ![T32Aux.lift3 (fun n => ‖ψ0 p.1‖ * T32Aux.chi ‖ψ1 p.1‖ n) (T32Aux.chi ‖ψ1 p.1‖)
        T32Aux.dlt (vm (p.1, 1)) (vm (p.1, 0)) (vm (p.1, 0)),
      T32Aux.lift3 (fun n => -‖ψ0 p.1‖ * T32Aux.chi ‖ψ1 p.1‖ n) (T32Aux.chi ‖ψ1 p.1‖)
        T32Aux.dlt (vm (p.1, 0)) (vm (p.1, 1)) (vm (p.1, 1))] p.2, ?_, ?_⟩
  · intro p q
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    have h00 := hv (x, 0) (y, 0)
    have h01 := hv (x, 0) (y, 1)
    have h10 := hv (x, 1) (y, 0)
    have h11 := hv (x, 1) (y, 1)
    simp [ampState, ampPerp, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
      T32Aux.inner_tensorVec_ket] at h00 h01 h10 h11
    have tA := T32Aux.chi_tsum (h1 x) (h1 y)
    have tB : ∑' n, (‖ψ0 x‖ * T32Aux.chi ‖ψ1 x‖ n) * T32Aux.chi ‖ψ1 y‖ n =
        ‖ψ0 x‖ * (1 / (2 * (‖ψ1 x‖ + ‖ψ1 y‖))) := by
      rw [← tA, ← tsum_mul_left]
      congr 1
      funext n
      ring
    have tC : ∑' n, T32Aux.chi ‖ψ1 x‖ n * (‖ψ0 y‖ * T32Aux.chi ‖ψ1 y‖ n) =
        ‖ψ0 y‖ * (1 / (2 * (‖ψ1 x‖ + ‖ψ1 y‖))) := by
      rw [← tA, ← tsum_mul_left]
      congr 1
      funext n
      ring
    have tB' : ∑' n, (-‖ψ0 x‖ * T32Aux.chi ‖ψ1 x‖ n) * T32Aux.chi ‖ψ1 y‖ n =
        -‖ψ0 x‖ * (1 / (2 * (‖ψ1 x‖ + ‖ψ1 y‖))) := by
      rw [← tA, ← tsum_mul_left]
      congr 1
      funext n
      ring
    have tC' : ∑' n, T32Aux.chi ‖ψ1 x‖ n * (-‖ψ0 y‖ * T32Aux.chi ‖ψ1 y‖ n) =
        -‖ψ0 y‖ * (1 / (2 * (‖ψ1 x‖ + ‖ψ1 y‖))) := by
      rw [← tA, ← tsum_mul_left]
      congr 1
      funext n
      ring
    have tD := T32Aux.dlt_tsum
    have hx : ((‖ψ0 x‖ : ℝ) : ℂ) ^ 2 + ((‖ψ1 x‖ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm x
    have hy : ((‖ψ0 y‖ : ℝ) : ℂ) ^ 2 + ((‖ψ1 y‖ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm y
    have hax : ((‖ψ0 x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h0 x).ne'
    have hay : ((‖ψ0 y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h0 y).ne'
    have hbx : ((‖ψ1 x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h1 x).ne'
    have hby : ((‖ψ1 y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h1 y).ne'
    have hbb : ((‖ψ1 x‖ : ℝ) : ℂ) + ((‖ψ1 y‖ : ℝ) : ℂ) ≠ 0 := by
      have : (0:ℝ) < ‖ψ1 x‖ + ‖ψ1 y‖ := by linarith [h1 x, h1 y]
      exact_mod_cast this.ne'
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [T32Aux.advForm_lift3 _ _ _ _ _ _ _ _ (hsA x) (hsB x) hsD (hsB y) (hsA y) hsD]
      simp only [h00, h01, h10, h11]
      simp only [tA, tB, tC, tB', tC', tD]
      simp [ampState, ampPerp, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
        T32Aux.inner_tensorVec_ket, T32Aux.tensorVec_smul]
      linear_combination (norm := skip)
        (-(inner ℂ (ψ1 x) (ψ1 y)) / (((‖ψ1 x‖ : ℝ) : ℂ) *
          (((‖ψ1 x‖ : ℝ) : ℂ) + ((‖ψ1 y‖ : ℝ) : ℂ)))) * hx +
        (-(inner ℂ (ψ1 x) (ψ1 y)) / (((‖ψ1 y‖ : ℝ) : ℂ) *
          (((‖ψ1 x‖ : ℝ) : ℂ) + ((‖ψ1 y‖ : ℝ) : ℂ)))) * hy
      field_simp
      ring
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [T32Aux.advForm_lift3 _ _ _ _ _ _ _ _ (hsA x) (hsB x) hsD (hsC y) (hsA y) hsD]
      simp only [h00, h01, h10, h11]
      simp only [tA, tB, tC, tB', tC', tD]
      simp [ampState, ampPerp, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
        T32Aux.inner_tensorVec_ket, T32Aux.tensorVec_smul]
      field_simp
      ring
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [T32Aux.advForm_lift3 _ _ _ _ _ _ _ _ (hsA x) (hsC x) hsD (hsB y) (hsA y) hsD]
      simp only [h00, h01, h10, h11]
      simp only [tA, tB, tC, tB', tC', tD]
      simp [ampState, ampPerp, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
        T32Aux.inner_tensorVec_ket, T32Aux.tensorVec_smul]
      field_simp
      ring
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [T32Aux.advForm_lift3 _ _ _ _ _ _ _ _ (hsA x) (hsC x) hsD (hsC y) (hsA y) hsD]
      simp only [h00, h01, h10, h11]
      simp only [tA, tB, tC, tB', tC', tD]
      simp [ampState, ampPerp, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
        T32Aux.inner_tensorVec_ket, T32Aux.tensorVec_smul]
      linear_combination (norm := skip)
        (-(inner ℂ (ψ0 x) (ψ0 y)) * ((‖ψ1 y‖ : ℝ) : ℂ) / (((‖ψ0 x‖ : ℝ) : ℂ) * ((‖ψ0 y‖ : ℝ) : ℂ) *
          (((‖ψ1 x‖ : ℝ) : ℂ) + ((‖ψ1 y‖ : ℝ) : ℂ)))) * hx +
        (-(inner ℂ (ψ0 x) (ψ0 y)) * ((‖ψ1 x‖ : ℝ) : ℂ) / (((‖ψ0 x‖ : ℝ) : ℂ) * ((‖ψ0 y‖ : ℝ) : ℂ) *
          (((‖ψ1 x‖ : ℝ) : ℂ) + ((‖ψ1 y‖ : ℝ) : ℂ)))) * hy
      field_simp
      ring
  · intro x s
    have hbx := h1 x
    have hax := h0 x
    have hx := hnorm x
    have nA := T32Aux.chi_tsum_sq (h1 x)
    have nB : ∑' n, (‖ψ0 x‖ * T32Aux.chi ‖ψ1 x‖ n) ^ 2 = ‖ψ0 x‖ ^ 2 * (1 / (4 * ‖ψ1 x‖)) := by
      rw [← nA, ← tsum_mul_left]
      congr 1
      funext n
      ring
    have nC : ∑' n, (-‖ψ0 x‖ * T32Aux.chi ‖ψ1 x‖ n) ^ 2 = ‖ψ0 x‖ ^ 2 * (1 / (4 * ‖ψ1 x‖)) := by
      rw [← nA, ← tsum_mul_left]
      congr 1
      funext n
      ring
    have nD := T32Aux.dlt_tsum_sq
    have ha1 : ‖ψ0 x‖ ^ 2 ≤ 1 := by nlinarith
    have ineq : ∀ A B : ℝ, 0 ≤ B →
        ((1 + 2 * ‖ψ1 x‖) * A + ‖ψ0 x‖ ^ 2 * B) / (4 * ‖ψ1 x‖) ≤
          (A + B) / (4 * ‖ψ1 x‖) + A / 2 := by
      intro A B hB
      have key : ((1 + 2 * ‖ψ1 x‖) * A + ‖ψ0 x‖ ^ 2 * B) / (4 * ‖ψ1 x‖) =
          (A + B) / (4 * ‖ψ1 x‖) + A / 2 - (1 - ‖ψ0 x‖ ^ 2) * B / (4 * ‖ψ1 x‖) := by
        field_simp
        ring
      rw [key]
      have : 0 ≤ (1 - ‖ψ0 x‖ ^ 2) * B / (4 * ‖ψ1 x‖) := by
        apply div_nonneg
        · exact mul_nonneg (by linarith) hB
        · linarith
      linarith
    have ineq' : ∀ A B : ℝ, 0 ≤ B →
        ((1 + 2 * ‖ψ1 x‖) * A + ‖ψ0 x‖ ^ 2 * B) / (4 * ‖ψ1 x‖) ≤
          (B + A) / (4 * ‖ψ1 x‖) + A / 2 := by
      intro A B hB
      rw [add_comm B A]
      exact ineq A B hB
    cases s
    · simp only [Bool.false_eq_true, if_false, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      rw [T32Aux.norm_sq_lift3 _ _ _ (hsB x) (hsA x) hsD,
        T32Aux.norm_sq_lift3 _ _ _ (hsC x) (hsA x) hsD, nA, nB, nC, nD]
      refine ⟨by field_simp; ring, ineq _ _ (sq_nonneg _), by field_simp; ring,
        ineq' _ _ (sq_nonneg _)⟩
    · simp only [if_true, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [T32Aux.norm_sq_lift3 _ _ _ (hsA x) (hsB x) hsD,
        T32Aux.norm_sq_lift3 _ _ _ (hsA x) (hsC x) hsD, nA, nB, nC, nD]
      refine ⟨by field_simp; ring, ineq _ _ (sq_nonneg _), by field_simp; ring,
        ineq' _ _ (sq_nonneg _)⟩
