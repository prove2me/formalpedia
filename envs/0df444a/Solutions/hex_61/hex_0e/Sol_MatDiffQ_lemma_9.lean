-- Prove2me | solution 1 for MatDiffQ.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:45:57.003495+00:00
-- url     : https://prove2.me/submissions/fac3483e-eea2-4414-9d73-76061dfa144e

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ
open Set

section arith

private lemma log_le_half (z : ℝ) (hz : 0 < z) : Real.log z ≤ z / 2 := by
  have h1 : Real.log (Real.sqrt z) = Real.log z / 2 := Real.log_sqrt hz.le
  have h2 : Real.log (Real.sqrt z) ≤ Real.sqrt z - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hz)
  have h3 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  nlinarith [sq_nonneg (Real.sqrt z - 2)]

/-- `N (log N - 1) ≤ log N!` -/
private lemma log_fact_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * (Real.log N - 1) ≤ Real.log (N.factorial) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Real.pow_div_factorial_le_exp (N : ℝ) hN0.le N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf] at h
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h2
  nlinarith

private lemma ell_ge_one (x : ℝ) : 1 ≤ ell x := le_max_left _ _

private lemma ell_le_self (L : ℝ) (hL : 1 ≤ L) : ell L ≤ L := by
  unfold ell
  apply max_le hL
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)
  linarith

private lemma choose_K (x : ℝ) (hx : 0 ≤ x) :
    ∃ K : ℕ, (K : ℝ) ≤ 9 * ell x / ell (ell x) ∧ 16 * x ≤ ((K + 1).factorial : ℝ) := by
  set L := ell x with hL
  set LL := ell L with hLL
  have hL1 : 1 ≤ L := ell_ge_one x
  have hLL1 : 1 ≤ LL := ell_ge_one L
  have hLLL : LL ≤ L := ell_le_self L hL1
  have hLLpos : 0 < LL := by linarith
  refine ⟨⌈8 * L / LL⌉₊, ?_, ?_⟩
  · have h1 : (⌈8 * L / LL⌉₊ : ℝ) ≤ 8 * L / LL + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 1 ≤ L / LL := by rw [le_div_iff₀ hLLpos]; linarith
    have h3 : 8 * L / LL + 1 ≤ 9 * L / LL := by
      rw [show 9 * L / LL = 8 * L / LL + L / LL by ring]
      linarith
    linarith
  · set N := ⌈8 * L / LL⌉₊ + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hNr : 8 * L / LL ≤ (N : ℝ) - 1 := by
      have := Nat.le_ceil (8 * L / LL)
      rw [hN]; push_cast; linarith
    -- `x ≤ e^L`
    have hxL : x ≤ Real.exp L := by
      rcases eq_or_lt_of_le hx with h0 | hpos
      · rw [← h0]; exact (Real.exp_pos _).le
      · have : Real.log x ≤ L := le_max_right _ _
        calc x = Real.exp (Real.log x) := (Real.exp_log hpos).symm
          _ ≤ Real.exp L := Real.exp_le_exp.2 this
    -- `L + 3 ≤ N (log N - 1)`
    have hkey : L + 3 ≤ (N : ℝ) * (Real.log N - 1) := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      by_cases hcase : Real.log L ≤ 1
      · have hLL' : LL = 1 := by
          rw [hLL]; unfold ell; exact max_eq_left hcase
        rw [hLL', div_one] at hNr
        have hN9 : (9 : ℝ) ≤ N := by linarith
        have hlog : 2 ≤ Real.log N := by
          rw [Real.le_log_iff_exp_le hN0]
          have := Real.exp_one_lt_d9
          calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 2.7182818286 ^ 2 := by gcongr
            _ ≤ N := by linarith
        nlinarith
      · push Not at hcase
        have hLL' : LL = Real.log L := by
          rw [hLL]; unfold ell; exact max_eq_right hcase.le
        set z := Real.log L with hz
        have hz1 : 1 < z := hcase
        have hLexp : L = Real.exp z := (Real.exp_log (by linarith)).symm
        rw [hLL'] at hNr
        have hNge : 8 * L / z ≤ N := by linarith
        have hpos : 0 < 8 * L / z := by positivity
        have hlogN : Real.log (8 * L / z) ≤ Real.log N := Real.log_le_log hpos hNge
        rw [Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith),
          ← hz] at hlogN
        have hlz := log_le_half z (by linarith)
        have hl8 : 1 ≤ Real.log 8 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have := Real.exp_one_lt_d9
          linarith
        have h1 : z / 2 ≤ Real.log N - 1 := by linarith
        have h2 : (8 * L / z) * (z / 2) = 4 * L := by field_simp; ring
        have h3 : (8 * L / z) * (z / 2) ≤ N * (Real.log N - 1) :=
          mul_le_mul hNge h1 (by linarith) hN0.le
        linarith
    have hfact := log_fact_ge N hN1
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hexp : Real.exp (L + 3) ≤ N.factorial := by
      rw [← Real.exp_log hf]
      exact Real.exp_le_exp.2 (by linarith)
    have h16 : 16 * Real.exp L ≤ Real.exp (L + 3) := by
      rw [Real.exp_add]
      have : (16 : ℝ) ≤ Real.exp 3 := by
        have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 := Real.exp_one_gt_d9
        have h4 : (27 / 10 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        rw [h2]
        nlinarith
      nlinarith [Real.exp_pos L]
    calc 16 * x ≤ 16 * Real.exp L := by linarith
      _ ≤ Real.exp (L + 3) := h16
      _ ≤ N.factorial := hexp

end arith

section tail

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma exp_tail (X : Matrix ι ι ℂ) (hX : ‖X‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖NormedSpace.exp X - ∑ p ∈ Finset.range n, ((p.factorial : ℂ)⁻¹) • X ^ p‖ ≤
      2 / n.factorial := by
  have hs : Summable (fun p : ℕ => ((p.factorial : ℂ)⁻¹) • X ^ p) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) X
  have hexp : NormedSpace.exp X = ∑' p : ℕ, ((p.factorial : ℂ)⁻¹) • X ^ p := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsplit := hs.sum_add_tsum_nat_add n
  have hdiff : NormedSpace.exp X - ∑ p ∈ Finset.range n, ((p.factorial : ℂ)⁻¹) • X ^ p =
      ∑' p : ℕ, (((p + n).factorial : ℂ)⁻¹) • X ^ (p + n) := by
    rw [hexp, ← hsplit]; abel
  rw [hdiff]
  set x := ‖X‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hrs : Summable (fun p : ℕ => x ^ p / p.factorial) := Real.summable_pow_div_factorial x
  have hrs' : Summable (fun p : ℕ => x ^ (p + n) / (p + n).factorial) :=
    (summable_nat_add_iff n).2 hrs
  have hterm : ∀ p : ℕ, ‖(((p + n).factorial : ℂ)⁻¹) • X ^ (p + n)‖ ≤ x ^ (p + n) / (p + n).factorial := by
    intro p
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact norm_pow_le' X (by omega)
  have hnormsum : Summable (fun p : ℕ => ‖(((p + n).factorial : ℂ)⁻¹) • X ^ (p + n)‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hterm hrs'
  have h1 : ‖∑' p : ℕ, (((p + n).factorial : ℂ)⁻¹) • X ^ (p + n)‖ ≤
      ∑' p : ℕ, x ^ (p + n) / (p + n).factorial :=
    (norm_tsum_le_tsum_norm hnormsum).trans (Summable.tsum_le_tsum hterm hnormsum hrs')
  have h2 : ∑' p : ℕ, x ^ (p + n) / (p + n).factorial =
      Real.exp x - ∑ p ∈ Finset.range n, x ^ p / p.factorial := by
    have := hrs.sum_add_tsum_nat_add n
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only
    rw [← this]
    ring
  have h3 := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hX) hn
  rw [abs_of_nonneg hx0] at h3
  have h4 : Real.exp x - ∑ p ∈ Finset.range n, x ^ p / p.factorial ≤
      x ^ n * ((n.succ : ℝ) / (n.factorial * n)) := (le_abs_self _).trans h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h5 : x ^ n * ((n.succ : ℝ) / (n.factorial * n)) ≤ 2 / n.factorial := by
    have hxn : x ^ n ≤ 1 := pow_le_one₀ hx0 hX
    have h6 : (n.succ : ℝ) / (n.factorial * n) ≤ 2 / n.factorial := by
      rw [div_le_div_iff₀ (by positivity) hf]
      push_cast
      nlinarith
    calc x ^ n * ((n.succ : ℝ) / (n.factorial * n)) ≤ 1 * ((n.succ : ℝ) / (n.factorial * n)) :=
          mul_le_mul_of_nonneg_right hxn (by positivity)
      _ ≤ 2 / n.factorial := by rw [one_mul]; exact h6
  linarith

end tail

section ident

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the Taylor polynomial `∑_{p ≤ K} (τ Y)^p / p!` -/
private noncomputable def TP (Y : Matrix ι ι ℂ) (τ : ℝ) (K : ℕ) : Matrix ι ι ℂ :=
  ∑ p ∈ Finset.range (K + 1), ((p.factorial : ℂ)⁻¹) • ((τ : ℂ) • Y) ^ p

private lemma matInt_sum_smul {α : Type} (s : Finset α) (c : α → ℝ → ℂ) (M : α → Matrix ι ι ℂ)
    (x y : ℝ) (hc : ∀ a ∈ s, IntervalIntegrable (c a) MeasureTheory.volume x y) :
    matInt (fun τ => ∑ a ∈ s, c a τ • M a) x y = ∑ a ∈ s, (∫ τ in x..y, c a τ) • M a := by
  ext i j
  simp only [matInt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_mul_const]
  · intro a ha
    exact (hc a ha).mul_const _

private lemma TP_prod (A B C : Matrix ι ι ℂ) (τ : ℝ) (K : ℕ) :
    TP Aᴴ τ K * C * TP B τ K = ∑ pq ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
      (((τ ^ (pq.1 + pq.2) / (pq.1.factorial * pq.2.factorial) : ℝ)) : ℂ) •
        (Aᴴ ^ pq.1 * C * B ^ pq.2) := by
  unfold TP
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [smul_pow, smul_pow, smul_smul, smul_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  congr 1
  push_cast
  field_simp
  ring

private lemma ICtilde_eq (A B C : Matrix ι ι ℂ) (h : ℝ) (K : ℕ) :
    ICtilde A B C h K = matInt (fun τ => TP Aᴴ τ K * C * TP B τ K) 0 h := by
  have hfun : (fun τ => TP Aᴴ τ K * C * TP B τ K) = fun τ =>
      ∑ pq ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
        (((τ ^ (pq.1 + pq.2) / (pq.1.factorial * pq.2.factorial) : ℝ)) : ℂ) •
          (Aᴴ ^ pq.1 * C * B ^ pq.2) := by
    funext τ; exact TP_prod A B C τ K
  rw [hfun, matInt_sum_smul]
  · unfold ICtilde
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have : ∫ τ in (0 : ℝ)..h, τ ^ (p + q) / (p.factorial * q.factorial) =
        (∫ τ in (0 : ℝ)..h, τ ^ (p + q)) / (p.factorial * q.factorial) :=
      intervalIntegral.integral_div _ _
    rw [this, integral_pow]
    have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
    have hq : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
    push_cast
    field_simp
    ring
  · intro pq _
    apply Continuous.intervalIntegrable
    exact Complex.continuous_ofReal.comp ((continuous_pow _).div_const _)

end ident

section bound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_exp_le (X : Matrix ι ι ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  calc ‖∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n‖ ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) • X ^ n‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖X‖ ^ n / n.factorial := by
        refine Summable.tsum_le_tsum (fun n => ?_) hs (Real.summable_pow_div_factorial ‖X‖)
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simpa using norm_one_le
        · exact norm_pow_le' X hn
    _ = Real.exp ‖X‖ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private noncomputable def entryL (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma matInt_eq_integral (f : ℝ → Matrix ι ι ℂ) (hf : Continuous f) (a b : ℝ) :
    matInt f a b = ∫ τ in a..b, f τ := by
  ext i j
  have := (entryL i j).intervalIntegral_comp_comm (hf.intervalIntegrable (μ := MeasureTheory.volume) a b)
  exact this

private lemma matInt_norm_le (f : ℝ → Matrix ι ι ℂ) (hf : Continuous f) (h M : ℝ) (hh : 0 ≤ h)
    (hb : ∀ τ ∈ Icc 0 h, ‖f τ‖ ≤ M) : ‖matInt f 0 h‖ ≤ M * h := by
  rw [matInt_eq_integral f hf]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (f := f) (C := M)
    (fun τ hτ => by
      rw [uIoc_of_le hh] at hτ
      exact hb τ ⟨hτ.1.le, hτ.2⟩)
  rw [sub_zero, abs_of_nonneg hh] at this
  exact this

private lemma expT_cont (Y : Matrix ι ι ℂ) : Continuous (fun τ : ℝ => expT τ Y) := by
  have h : ∀ u : ℝ, HasDerivAt (fun s => NormedSpace.exp (s • Y)) (NormedSpace.exp (u • Y) * Y) u :=
    fun u => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
  have heq : (fun τ : ℝ => expT τ Y) = fun s => NormedSpace.exp (s • Y) := by
    funext s; unfold expT mexp; rw [Complex.coe_smul]
  rw [heq]
  exact continuous_iff_continuousAt.2 (fun u => (h u).continuousAt)

private lemma TP_cont (Y : Matrix ι ι ℂ) (K : ℕ) : Continuous (fun τ : ℝ => TP Y τ K) := by
  unfold TP
  apply continuous_finset_sum
  intro p _
  have h1 : Continuous (fun τ : ℝ => (τ : ℂ) • Y) := Complex.continuous_ofReal.smul continuous_const
  exact (h1.pow p).const_smul ((p.factorial : ℂ)⁻¹)

private lemma TP_close (Y : Matrix ι ι ℂ) (τ : ℝ) (K : ℕ) (hτ : 0 ≤ τ) (hY : τ * ‖Y‖ ≤ 1) :
    ‖expT τ Y - TP Y τ K‖ ≤ 2 / (K + 1).factorial := by
  unfold expT mexp TP
  apply exp_tail
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]; exact hY
  · omega

private lemma IC_close (A B C : Matrix ι ι ℂ) (h : ℝ) (hh : 0 < h) (hA : h * ‖A‖ ≤ 1)
    (hB : h * ‖B‖ ≤ 1) (K : ℕ) :
    ‖ICmat A B C h - ICtilde A B C h K‖ ≤ 16 * ‖C‖ * h / (K + 1).factorial := by
  set r : ℝ := 2 / (K + 1).factorial with hr
  have hf : (0 : ℝ) < (K + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 2 := by
    rw [hr, div_le_iff₀ hf]
    have : (1 : ℝ) ≤ (K + 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    linarith
  have hAh : ‖Aᴴ‖ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A
  have hcont1 : Continuous (fun τ => expT τ Aᴴ * C * expT τ B) :=
    ((expT_cont Aᴴ).mul continuous_const).mul (expT_cont B)
  have hcont2 : Continuous (fun τ => TP Aᴴ τ K * C * TP B τ K) :=
    ((TP_cont Aᴴ K).mul continuous_const).mul (TP_cont B K)
  have hcont3 : Continuous (fun τ => expT τ Aᴴ * C * expT τ B - TP Aᴴ τ K * C * TP B τ K) :=
    hcont1.sub hcont2
  have hdiff : ICmat A B C h - ICtilde A B C h K =
      matInt (fun τ => expT τ Aᴴ * C * expT τ B - TP Aᴴ τ K * C * TP B τ K) 0 h := by
    rw [ICtilde_eq]
    unfold ICmat
    rw [matInt_eq_integral _ hcont1, matInt_eq_integral _ hcont2,
      matInt_eq_integral _ hcont3,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  rw [hdiff]
  have hpt : ∀ τ ∈ Icc 0 h, ‖expT τ Aᴴ * C * expT τ B - TP Aᴴ τ K * C * TP B τ K‖ ≤ 8 * r * ‖C‖ := by
    intro τ hτ
    have hτA : τ * ‖Aᴴ‖ ≤ 1 := by
      rw [hAh]; calc τ * ‖A‖ ≤ h * ‖A‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
        _ ≤ 1 := hA
    have hτB : τ * ‖B‖ ≤ 1 := by
      calc τ * ‖B‖ ≤ h * ‖B‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
        _ ≤ 1 := hB
    have h1 := TP_close Aᴴ τ K hτ.1 hτA
    have h2 := TP_close B τ K hτ.1 hτB
    have hEB : ‖expT τ B‖ ≤ 3 := by
      unfold expT mexp
      refine (norm_exp_le _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have := Real.exp_one_lt_d9
      calc Real.exp (τ * ‖B‖) ≤ Real.exp 1 := Real.exp_le_exp.2 hτB
        _ ≤ 3 := by linarith
    have hEA : ‖expT τ Aᴴ‖ ≤ 3 := by
      unfold expT mexp
      refine (norm_exp_le _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have := Real.exp_one_lt_d9
      calc Real.exp (τ * ‖Aᴴ‖) ≤ Real.exp 1 := Real.exp_le_exp.2 hτA
        _ ≤ 3 := by linarith
    have hPA : ‖TP Aᴴ τ K‖ ≤ 5 := by
      have : TP Aᴴ τ K = expT τ Aᴴ - (expT τ Aᴴ - TP Aᴴ τ K) := by abel
      rw [this]
      calc ‖expT τ Aᴴ - (expT τ Aᴴ - TP Aᴴ τ K)‖ ≤ ‖expT τ Aᴴ‖ + ‖expT τ Aᴴ - TP Aᴴ τ K‖ :=
            norm_sub_le _ _
        _ ≤ 3 + 2 := add_le_add hEA (h1.trans hr2)
        _ = 5 := by norm_num
    have hsplit : expT τ Aᴴ * C * expT τ B - TP Aᴴ τ K * C * TP B τ K =
        (expT τ Aᴴ - TP Aᴴ τ K) * C * expT τ B + TP Aᴴ τ K * C * (expT τ B - TP B τ K) := by
      noncomm_ring
    rw [hsplit]
    have hC0 : 0 ≤ ‖C‖ := norm_nonneg _
    calc ‖(expT τ Aᴴ - TP Aᴴ τ K) * C * expT τ B + TP Aᴴ τ K * C * (expT τ B - TP B τ K)‖
        ≤ ‖(expT τ Aᴴ - TP Aᴴ τ K) * C * expT τ B‖ + ‖TP Aᴴ τ K * C * (expT τ B - TP B τ K)‖ :=
          norm_add_le _ _
      _ ≤ ‖expT τ Aᴴ - TP Aᴴ τ K‖ * ‖C‖ * ‖expT τ B‖ + ‖TP Aᴴ τ K‖ * ‖C‖ * ‖expT τ B - TP B τ K‖ := by
          apply add_le_add
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ r * ‖C‖ * 3 + 5 * ‖C‖ * r := by
          apply add_le_add
          · exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hC0) hEB (norm_nonneg _) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_right hPA hC0) h2 (norm_nonneg _) (by positivity)
      _ = 8 * r * ‖C‖ := by ring
  have := matInt_norm_le _ hcont3 h (8 * r * ‖C‖) hh.le hpt
  refine this.trans (le_of_eq ?_)
  rw [hr]
  field_simp
  ring

end bound

/-- **Lemma 9** (Truncated Taylor series approximation to `I_C`; arXiv:2605.16195v1, p. 19).
There is a universal constant `C₀` such that for `h > 0` with `h ≤ min{1/‖A‖, 1/‖B‖}` and
`ϵ_trunc > 0` there is a cutoff `K ≤ C₀ ℓ(‖C‖h/ϵ_trunc)/ℓ(ℓ(‖C‖h/ϵ_trunc))` for which
`Ĩ_C = ∑_{p,q=0}^{K} (A†)^p C B^q h^{p+q+1}/(p! q! (p+q+1))` satisfies `‖I_C − Ĩ_C‖ ≤ ϵ_trunc`,
where `I_C = ∫₀ʰ dτ e^{(h−τ)A†} C e^{(h−τ)B}` and `ℓ(x) = max{1, ln x}`. -/
theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) (h ε : ℝ),
        0 < h → h * specNorm A ≤ 1 → h * specNorm B ≤ 1 → 0 < ε →
        ∃ K : ℕ, (K : ℝ) ≤ C₀ * ell (specNorm C * h / ε) / ell (ell (specNorm C * h / ε)) ∧
          specNorm (ICmat A B C h - ICtilde A B C h K) ≤ ε := by
  refine ⟨9, by norm_num, ?_⟩
  intro ι _ _ A B C h ε hh hA hB hε
  have hx : 0 ≤ specNorm C * h / ε := by
    have : 0 ≤ specNorm C := norm_nonneg _
    positivity
  obtain ⟨K, hK, hfact⟩ := choose_K (specNorm C * h / ε) hx
  refine ⟨K, hK, ?_⟩
  have hf : (0 : ℝ) < (K + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := IC_close A B C h hh hA hB K
  show ‖ICmat A B C h - ICtilde A B C h K‖ ≤ ε
  refine h1.trans ?_
  rw [div_le_iff₀ hf]
  have h2 : 16 * (specNorm C * h / ε) * ε = 16 * ‖C‖ * h := by
    show 16 * (‖C‖ * h / ε) * ε = 16 * ‖C‖ * h
    field_simp
  have h3 := mul_le_mul_of_nonneg_right hfact hε.le
  rw [h2] at h3
  linarith
