-- Prove2me | solution 1 for CumulantFermion.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:06:16.729454+00:00
-- url     : https://prove2.me/submissions/9339ce73-15ab-452f-b1d6-536979f1ddfe

import Definitions.hex_4f.hex_a1.Def_CumulantFermion_Fock

set_option autoImplicit false

noncomputable section

open Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem cf310_pow_deriv {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) (t : ℝ) (n : ℕ) :
    ∃ D : Matrix m m ℂ, HasDerivAt (fun s : ℝ => (A + (s : ℂ) • B) ^ n) D t ∧
      ∀ k : ℕ, (D * (A + (t : ℂ) • B) ^ k).trace
        = (n : ℂ) * (B * (A + (t : ℂ) • B) ^ (n + k - 1)).trace := by
  have hM : HasDerivAt (fun s : ℝ => A + (s : ℂ) • B) B t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have := (hasDerivAt_const t A).add (h1.smul_const B)
    simp only [one_smul, zero_add] at this
    exact this
  induction n with
  | zero => exact ⟨0, by
      have := hasDerivAt_const t (1 : Matrix m m ℂ)
      simp only [pow_zero]
      exact this, by simp⟩
  | succ n ih =>
    obtain ⟨D, hD, hk⟩ := ih
    refine ⟨B * (A + (t : ℂ) • B) ^ n + (A + (t : ℂ) • B) * D, ?_, ?_⟩
    · have := hM.mul hD
      simp only [pow_succ']
      exact this
    · intro k
      have e1 : n + 1 + k - 1 = n + k := by omega
      have e2 : n + (k + 1) - 1 = n + k := by omega
      have h2 := hk (k + 1)
      rw [add_mul, trace_add, mul_assoc, ← pow_add, mul_assoc (A + (t : ℂ) • B),
        trace_mul_comm (A + (t : ℂ) • B), mul_assoc D, ← pow_succ, h2, e2, e1]
      push_cast
      ring

theorem cf310_trace_exp_deriv {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    (A B : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (A + (t : ℂ) • B)).trace) ((B * NormedSpace.exp A).trace) 0 := by
  let T : Matrix m m ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap m ℂ ℂ)
  have hT : ∀ M, T M = M.trace := fun M => rfl
  let g : ℕ → ℝ → ℂ := fun n t => ((n.factorial : ℂ))⁻¹ * ((A + (t : ℂ) • B) ^ n).trace
  let g' : ℕ → ℝ → ℂ := fun n t =>
    ((n.factorial : ℂ))⁻¹ * ((n : ℂ) * (B * (A + (t : ℂ) • B) ^ (n - 1)).trace)
  have hexp : ∀ x : Matrix m m ℂ,
      HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
    intro x
    have h := NormedSpace.expSeries_summable' (𝕂 := ℂ) x
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix m m ℂ)) x]
    exact h.hasSum
  have hent : ∀ (M : Matrix m m ℂ) (i : m), ‖M i i‖ ≤ ‖M‖ := by
    intro M i
    rw [Matrix.linfty_opNorm_def]
    have h1 := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
    have h2 : ‖M i i‖₊ ≤ ∑ j, ‖M i j‖₊ :=
      Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ i)
    exact_mod_cast h2.trans h1
  have htr : ∀ M : Matrix m m ℂ, ‖M.trace‖ ≤ (Fintype.card m : ℝ) * ‖M‖ := by
    intro M
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hent M i).trans ?_
    simp
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := by
    intro n y
    obtain ⟨D, hD, hk⟩ := cf310_pow_deriv A B y n
    have h1 := ((T.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt y hD
    have h2 := h1.const_mul ((n.factorial : ℂ))⁻¹
    have h3 := hk 0
    simp only [pow_zero, mul_one, add_zero] at h3
    have h4 : (T.restrictScalars ℝ) D = (n : ℂ) * (B * (A + (y : ℂ) • B) ^ (n - 1)).trace := by
      simpa [hT] using h3
    have h5 : g' n y = ((n.factorial : ℂ))⁻¹ * (T.restrictScalars ℝ) D := by rw [h4]
    rw [h5]
    exact h2
  set R : ℝ := ‖A‖ + ‖B‖ with hR
  set K : ℝ := (Fintype.card m : ℝ) * ‖B‖ with hK
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else K * (R ^ (n - 1) / ((n - 1).factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using (Real.summable_pow_div_factorial R).mul_left K
  have hbound : ∀ n y, y ∈ Metric.ball (0 : ℝ) 1 → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hy' : |y| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy; exact hy.le
    cases n with
    | zero => simp [g', u]
    | succ k =>
      have hM : ‖A + (y : ℂ) • B‖ ≤ R := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_right hy' (norm_nonneg B)
        rw [hR]; linarith
      have e : ((k + 1).factorial : ℂ)⁻¹ * (((k + 1 : ℕ) : ℂ) * (B * (A + (y : ℂ) • B) ^ k).trace)
          = ((k.factorial : ℂ))⁻¹ * (B * (A + (y : ℂ) • B) ^ k).trace := by
        rw [Nat.factorial_succ]; push_cast
        have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        field_simp
      simp only [g', u, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
      rw [e, norm_mul, norm_inv, Complex.norm_natCast]
      have h5 : ‖(B * (A + (y : ℂ) • B) ^ k).trace‖ ≤ K * R ^ k := by
        refine (htr _).trans ?_
        rw [hK, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans ?_) (norm_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) hM k
      have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      calc (k.factorial : ℝ)⁻¹ * ‖(B * (A + (y : ℂ) • B) ^ k).trace‖
          ≤ (k.factorial : ℝ)⁻¹ * (K * R ^ k) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = K * (R ^ k / k.factorial) := by field_simp
  have hS : Summable fun n => g n 0 := by
    have := ((hexp A).mapL T).summable
    refine this.congr fun n => ?_
    simp [g, hT, Matrix.trace_smul]
  have key := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball (0:ℝ) 1).isPreconnected
    (fun n y _ => hg n y) hbound (Metric.mem_ball_self one_pos) hS (Metric.mem_ball_self (one_pos))
  have hfun : (fun t : ℝ => (NormedSpace.exp (A + (t : ℂ) • B)).trace) = fun t => ∑' n, g n t := by
    funext t
    have := ((hexp (A + (t : ℂ) • B)).mapL T)
    rw [← hT, ← this.tsum_eq]
    refine tsum_congr fun n => ?_
    simp [g, hT, Matrix.trace_smul]
  have hval : ∑' n, g' n 0 = (B * NormedSpace.exp A).trace := by
    have h1 := (hexp A).mul_left B
    have h2 := h1.mapL T
    have h3 : HasSum (fun n => g' (n + 1) 0) ((B * NormedSpace.exp A).trace) := by
      have e : (fun n : ℕ => g' (n + 1) 0)
          = fun b : ℕ => T (B * ((b.factorial : ℂ)⁻¹) • A ^ b) := by
        funext n
        have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simp only [g', hT, Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        simp [Matrix.trace_smul]
        field_simp
      rw [e]
      exact h2
    have h4 := (hasSum_nat_add_iff (f := fun n => g' n 0) 1).mp h3
    simpa [g'] using h4.tsum_eq
  rw [hfun]
  rw [hval] at key
  exact key

open ComplexOrder in
theorem cf310_slit {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    (H : Matrix m m ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (-(β : ℂ) • H)).trace ∈ Complex.slitPlane := by
  set X : Matrix m m ℂ := NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H) with hX
  have hXH : Xᴴ = X := by
    rw [hX, ← Matrix.exp_conjTranspose]
    congr 1
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hXX : X * Xᴴ = NormedSpace.exp (-(β : ℂ) • H) := by
    rw [hXH, hX]
    refine (NormedSpace.exp_add_of_commute (Commute.refl (-((β / 2 : ℝ) : ℂ) • H))).symm.trans ?_
    congr 1
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [← hXX]
  have hpos := (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg
  have hne : (X * Xᴴ).trace ≠ 0 := by
    intro h
    have := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h
    have h1 : X * NormedSpace.exp ((((β / 2 : ℝ) : ℂ)) • H) = 1 := by
      have hc : Commute (-((β / 2 : ℝ) : ℂ) • H) (((β / 2 : ℝ) : ℂ) • H) :=
        ((Commute.refl H).smul_left _).smul_right _
      rw [hX]
      refine (NormedSpace.exp_add_of_commute hc).symm.trans ?_
      simp
    rw [this, zero_mul] at h1
    exact zero_ne_one h1
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.nonneg_iff] at hpos
  rcases hpos with ⟨h1, h2⟩
  refine lt_of_le_of_ne h1 ?_
  intro h
  apply hne
  apply Complex.ext
  · simpa using h.symm
  · simpa using h2.symm

theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (H O : CumulantFermion.Op Ω) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) :
    HasDerivAt (fun lam : ℝ => Complex.log (CumulantFermion.partFn β (H + (lam : ℂ) • O)))
      (-(β : ℂ) * (O * NormedSpace.exp (-(β : ℂ) • H)).trace / CumulantFermion.partFn β H) 0 := by
  have h1 := cf310_trace_exp_deriv (-(β : ℂ) • H) (-(β : ℂ) • O)
  have hf : (fun t : ℝ => (NormedSpace.exp (-(β : ℂ) • H + (t : ℂ) • -(β : ℂ) • O)).trace)
      = fun lam : ℝ => CumulantFermion.partFn β (H + (lam : ℂ) • O) := by
    funext t
    simp only [CumulantFermion.partFn, smul_add, smul_comm (t : ℂ) (-(β : ℂ)) O]
  rw [hf] at h1
  have h2 : (-(β : ℂ) • O * NormedSpace.exp (-(β : ℂ) • H)).trace
      = -(β : ℂ) * (O * NormedSpace.exp (-(β : ℂ) • H)).trace := by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [h2] at h1
  have h3 : CumulantFermion.partFn β (H + ((0 : ℝ) : ℂ) • O) = CumulantFermion.partFn β H := by simp
  have h4 := h1.clog_real (by rw [h3]; exact cf310_slit H hH β)
  rw [h3] at h4
  exact h4
