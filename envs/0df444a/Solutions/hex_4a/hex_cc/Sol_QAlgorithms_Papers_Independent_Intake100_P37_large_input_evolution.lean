-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P37.large_input_evolution
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:25:06.051263+00:00
-- url     : https://prove2.me/submissions/afd7327f-20ad-42c4-909c-ede758e1e1fa

import Definitions.hex_b7.hex_07.Def_QAlgorithms_Papers_Independent_Intake100_P37

noncomputable section
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P37
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable Classical.decEq

theorem p37_prop_col {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (v : ℝ → Fin n → ℂ)
    (hv0 : ∀ i, v 0 i = if i = j then 1 else 0)
    (hv : ∀ t i, HasDerivAt (fun s => v s i) (-Complex.I * ∑ k, H i k * v t k) t) :
    ∀ t i, QAlgorithms.Papers.Independent.Claimed50.P15.propagator H t i j = v t i := by
  set X : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • H with hX
  have hprop : ∀ t : ℝ, QAlgorithms.Papers.Independent.Claimed50.P15.propagator H t
      = NormedSpace.exp ((t : ℂ) • X) := by
    intro t
    unfold QAlgorithms.Papers.Independent.Claimed50.P15.propagator
    rw [hX, smul_smul]; congr 2; ring
  let u : ℝ → Fin n → ℂ := fun t i => NormedSpace.exp ((t : ℂ) • X) i j
  have hu : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => u s i) ((X * NormedSpace.exp ((t : ℂ) • X)) i j) t := by
    intro t i
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
    have h1 := L.hasFDerivAt.comp_hasDerivAt (t : ℂ) (hasDerivAt_exp_smul_const' (𝕂 := ℂ) X (t : ℂ))
    exact h1.comp_ofReal
  let F : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecLin X).restrictScalars ℝ)
  have key : u = v := by
    refine ODE_solution_unique_univ (v := fun _ x => F x) (s := fun _ => Set.univ)
      (K := ‖F‖₊) (t₀ := 0) (fun _ => F.lipschitz.lipschitzOnWith) ?_ ?_ ?_
    · intro t
      refine ⟨?_, trivial⟩
      rw [hasDerivAt_pi]
      intro i
      refine (hu t i).congr_deriv ?_
      simp [F, Matrix.mul_apply, Matrix.mulVec, dotProduct, u]
    · intro t
      refine ⟨?_, trivial⟩
      rw [hasDerivAt_pi]
      intro i
      refine (hv t i).congr_deriv ?_
      simp [F, Matrix.mulVec, dotProduct, hX, Finset.mul_sum]
    · funext i
      simp [u, hv0, Matrix.one_apply]
  intro t i
  rw [hprop]
  exact congrFun (congrFun key t) i

def p37w (A : ℕ) (ω : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (-Complex.I) ^ k * (Real.sqrt (Nat.choose A k : ℝ) : ℂ) * Complex.cos (ω * z) ^ (A - k) *
    Complex.sin (ω * z) ^ k

theorem p37_choose_real (A p : ℕ) (h : p + 1 ≤ A) :
    ((A.choose (p + 1) : ℝ)) * ((p : ℝ) + 1) = (A.choose p : ℝ) * ((A : ℝ) - p) := by
  have h1 := Nat.choose_succ_right_eq A p
  have h2 : ((A.choose (p + 1) * (p + 1) : ℕ) : ℝ) = ((A.choose p * (A - p) : ℕ) : ℝ) := by
    rw [h1]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
  push_cast at h2
  exact h2

theorem p37_sqrt1 (A p : ℕ) (h : p + 1 ≤ A) :
    Real.sqrt (((p : ℝ) + 1) * ((A : ℝ) - p)) * Real.sqrt (A.choose p) =
      ((p : ℝ) + 1) * Real.sqrt (A.choose (p + 1)) := by
  have hA : (0 : ℝ) ≤ (A : ℝ) - p := by
    have : ((p : ℝ) + 1) ≤ A := by exact_mod_cast h
    linarith
  have hp : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  rw [← Real.sqrt_mul (mul_nonneg hp hA)]
  have e : ((p : ℝ) + 1) * ((A : ℝ) - p) * (A.choose p : ℝ) =
      ((p : ℝ) + 1) ^ 2 * (A.choose (p + 1) : ℝ) := by
    have := p37_choose_real A p h
    nlinarith [this]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]

theorem p37_sqrt2 (A p : ℕ) (h : p + 1 ≤ A) :
    Real.sqrt (((p : ℝ) + 1) * ((A : ℝ) - p)) * Real.sqrt (A.choose (p + 1)) =
      ((A : ℝ) - p) * Real.sqrt (A.choose p) := by
  have hA : (0 : ℝ) ≤ (A : ℝ) - p := by
    have : ((p : ℝ) + 1) ≤ A := by exact_mod_cast h
    linarith
  have hp : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  rw [← Real.sqrt_mul (mul_nonneg hp hA)]
  have e : ((p : ℝ) + 1) * ((A : ℝ) - p) * (A.choose (p + 1) : ℝ) =
      ((A : ℝ) - p) ^ 2 * (A.choose p : ℝ) := by
    have := p37_choose_real A p h
    nlinarith [this]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]

theorem p37_wderiv (A : ℕ) (ω : ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (p37w A ω k)
      ((-Complex.I) ^ k * (Real.sqrt (Nat.choose A k : ℝ) : ℂ) *
        (((A - k : ℕ) : ℂ) * Complex.cos (ω * z) ^ (A - k - 1) * (-Complex.sin (ω * z) * ω) *
            Complex.sin (ω * z) ^ k +
          Complex.cos (ω * z) ^ (A - k) *
            ((k : ℂ) * Complex.sin (ω * z) ^ (k - 1) * (Complex.cos (ω * z) * ω)))) z := by
  have hlin : HasDerivAt (fun z : ℂ => (ω : ℂ) * z) (ω : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (ω : ℂ)
  have h := (((hlin.ccos).pow (A - k)).mul ((hlin.csin).pow k)).const_mul
    ((-Complex.I) ^ k * (Real.sqrt (Nat.choose A k : ℝ) : ℂ))
  have hf : p37w A ω k = fun z : ℂ => (-Complex.I) ^ k * (Real.sqrt (Nat.choose A k : ℝ) : ℂ) *
      (Complex.cos (ω * z) ^ (A - k) * Complex.sin (ω * z) ^ k) := by
    funext y; unfold p37w; ring
  rw [hf]
  exact h


theorem p37_wode (A : ℕ) (ω : ℝ) (i : ℕ) (z : ℂ) :
    HasDerivAt (p37w A ω i)
      (-Complex.I * ((if 1 ≤ i then (ω : ℂ) *
            (Real.sqrt ((((i - 1 : ℕ) : ℝ) + 1) * ((A : ℝ) - ((i - 1 : ℕ) : ℝ))) : ℂ) *
              p37w A ω (i - 1) z else 0) +
        (if i + 1 ≤ A then (ω : ℂ) *
            (Real.sqrt (((i : ℝ) + 1) * ((A : ℝ) - (i : ℝ))) : ℂ) * p37w A ω (i + 1) z else 0))) z := by
  refine (p37_wderiv A ω i z).congr_deriv ?_
  have ha : (-Complex.I) ^ i * (Real.sqrt (Nat.choose A i : ℝ) : ℂ) *
      (Complex.cos (ω * z) ^ (A - i) *
            ((i : ℂ) * Complex.sin (ω * z) ^ (i - 1) * (Complex.cos (ω * z) * ω))) =
      -Complex.I * (if 1 ≤ i then (ω : ℂ) *
            (Real.sqrt ((((i - 1 : ℕ) : ℝ) + 1) * ((A : ℝ) - ((i - 1 : ℕ) : ℝ))) : ℂ) *
              p37w A ω (i - 1) z else 0) := by
    rcases i with _ | p
    · simp
    · by_cases hpA : p + 1 ≤ A
      · obtain ⟨n, hn⟩ : ∃ n, A = p + 1 + n := ⟨A - (p + 1), by omega⟩
        have e1 : A - (p + 1) = n := by omega
        have e2 : A - p = n + 1 := by omega
        have G := congrArg (fun x : ℝ => (x : ℂ)) (p37_sqrt1 A p hpA)
        simp only [Complex.ofReal_mul] at G
        simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, if_true, p37w, e1, e2]
        push_cast at G ⊢
        linear_combination (Complex.I * ω * (-Complex.I) ^ p * Complex.cos (ω * z) ^ (n + 1) *
          Complex.sin (ω * z) ^ p) * G
      · have hc : A.choose (p + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rcases Nat.lt_or_ge A p with h0 | h0
        · have h0' : A.choose p = 0 := Nat.choose_eq_zero_of_lt h0
          simp [hc, p37w, h0']
        · have : (A : ℝ) = p := by
            have : A = p := by omega
            exact_mod_cast this
          simp [hc, this]
  have hb : (-Complex.I) ^ i * (Real.sqrt (Nat.choose A i : ℝ) : ℂ) *
      (((A - i : ℕ) : ℂ) * Complex.cos (ω * z) ^ (A - i - 1) * (-Complex.sin (ω * z) * ω) *
            Complex.sin (ω * z) ^ i) =
      -Complex.I * (if i + 1 ≤ A then (ω : ℂ) *
            (Real.sqrt (((i : ℝ) + 1) * ((A : ℝ) - (i : ℝ))) : ℂ) * p37w A ω (i + 1) z else 0) := by
    by_cases hiA : i + 1 ≤ A
    · obtain ⟨n, hn⟩ : ∃ n, A = i + 1 + n := ⟨A - (i + 1), by omega⟩
      have e1 : A - (i + 1) = n := by omega
      have e2 : A - i - 1 = n := by omega
      have e3 : ((A - i : ℕ) : ℂ) = (A : ℂ) - i := by
        rw [Nat.cast_sub (by omega)]
      have G := congrArg (fun x : ℝ => (x : ℂ)) (p37_sqrt2 A i hiA)
      simp only [Complex.ofReal_mul] at G
      simp only [hiA, if_true, p37w, e1, e2, e3]
      push_cast at G ⊢
      linear_combination (Complex.I * (-Complex.I) ^ (i + 1) * ω * Complex.cos (ω * z) ^ n *
          Complex.sin (ω * z) ^ (i + 1)) * G +
        (-((Real.sqrt (Nat.choose A i : ℝ) : ℂ) * ((A : ℂ) - i) * Complex.cos (ω * z) ^ n *
          Complex.sin (ω * z) ^ (i + 1) * ω * (-Complex.I) ^ i)) * Complex.I_sq
    · have : A - i = 0 := by omega
      simp [hiA, this]
  rw [mul_add, mul_add, ← ha, ← hb]
  ring


theorem p37_sum1 (A : ℕ) (i : Fin (A + 1)) (g : ℕ → ℂ) :
    (∑ k : Fin (A + 1), (if i.val = k.val + 1 then g k.val else 0)) =
      if 1 ≤ i.val then g (i.val - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (A + 1))]
    · rw [if_pos (by simp; omega)]
    · intro b _ hb
      rw [if_neg]
      intro e
      apply hb
      ext
      simp
      omega
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]; omega

theorem p37_sum2 (A : ℕ) (i : Fin (A + 1)) (g : ℕ → ℂ) :
    (∑ k : Fin (A + 1), (if k.val = i.val + 1 then g k.val else 0)) =
      if i.val + 1 ≤ A then g (i.val + 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (A + 1))]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      intro e
      apply hb
      ext
      simp
      omega
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]; have := k.isLt; omega

theorem p37_leading (A m : ℕ) (gamma t : ℝ) (l : Fin (A + 1)) :
    leadingAmplitude A m gamma t l = p37w A (gamma * Real.sqrt m) l.val (t : ℂ) := by
  unfold leadingAmplitude
  refine p37_prop_col (leadingTransfer A m gamma) 0
    (fun s i => p37w A (gamma * Real.sqrt m) i.val (s : ℂ)) ?_ ?_ t l
  · intro i
    by_cases hi : i = 0
    · subst hi; simp [p37w]
    · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [p37w, hi, this]
  · intro s i
    refine ((p37_wode A (gamma * Real.sqrt m) i.val (s : ℂ)).comp_ofReal).congr_deriv ?_
    congr 1
    have hsplit : ∀ k : Fin (A + 1), leadingTransfer A m gamma i k *
        p37w A (gamma * Real.sqrt m) k.val (s : ℂ) =
        (if i.val = k.val + 1 then ((gamma * Real.sqrt m : ℝ) : ℂ) *
            (Real.sqrt (((k.val : ℝ) + 1) * ((A : ℝ) - (k.val : ℝ))) : ℂ) *
              p37w A (gamma * Real.sqrt m) k.val (s : ℂ) else 0) +
        (if k.val = i.val + 1 then ((gamma * Real.sqrt m : ℝ) : ℂ) *
            (Real.sqrt (((i.val : ℝ) + 1) * ((A : ℝ) - (i.val : ℝ))) : ℂ) *
              p37w A (gamma * Real.sqrt m) k.val (s : ℂ) else 0) := by
      intro k
      unfold leadingTransfer
      by_cases h1 : i.val = k.val + 1
      · have h2 : ¬ k.val = i.val + 1 := by omega
        rw [if_pos h1, if_pos h1, if_neg h2]; push_cast; ring
      · by_cases h2 : k.val = i.val + 1
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; push_cast; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib,
      p37_sum1 A i (fun n => ((gamma * Real.sqrt m : ℝ) : ℂ) *
            (Real.sqrt (((n : ℝ) + 1) * ((A : ℝ) - (n : ℝ))) : ℂ) *
              p37w A (gamma * Real.sqrt m) n (s : ℂ)),
      p37_sum2 A i (fun n => ((gamma * Real.sqrt m : ℝ) : ℂ) *
            (Real.sqrt (((i.val : ℝ) + 1) * ((A : ℝ) - (i.val : ℝ))) : ℂ) *
              p37w A (gamma * Real.sqrt m) n (s : ℂ))]


theorem p37_tend (g c d : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ => ((Real.sqrt n : ℂ)⁻¹) *
      ((g : ℂ) * (Real.sqrt (c * ((n : ℝ) + d)) : ℂ))) Filter.atTop
      (nhds ((g : ℂ) * (Real.sqrt c : ℂ))) := by
  have hr : Filter.Tendsto (fun n : ℕ => g * Real.sqrt c * Real.sqrt (1 + d / n)) Filter.atTop
      (nhds (g * Real.sqrt c * Real.sqrt (1 + 0))) :=
    (((tendsto_const_div_atTop_nhds_zero_nat d).const_add 1).sqrt).const_mul _
  have h2 := (Complex.continuous_ofReal.tendsto _).comp hr
  simp only [add_zero, Real.sqrt_one, mul_one] at h2
  have h3 : Filter.Tendsto (fun n : ℕ => ((g * Real.sqrt c * Real.sqrt (1 + d / n) : ℝ) : ℂ))
      Filter.atTop (nhds ((g : ℂ) * (Real.sqrt c : ℂ))) := by
    have e : ((g : ℂ) * (Real.sqrt c : ℂ)) = ((g * Real.sqrt c : ℝ) : ℂ) := by push_cast; ring
    rw [e]; exact h2
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (c * ((n : ℝ) + d)) =
      Real.sqrt c * (Real.sqrt n * Real.sqrt (1 + d / n)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n), ← Real.sqrt_mul hc]
    congr 1
    field_simp
  have hne : (Real.sqrt n : ℂ) ≠ 0 := by
    have : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    exact_mod_cast this
  rw [hs]
  push_cast
  field_simp

theorem solution (A m : ℕ) (hm : 1 ≤ m) (gamma t : ℝ) :
    (∀ l : Fin (A + 1), leadingAmplitude A m gamma t l =
      (-Complex.I) ^ l.val * (Real.sqrt (Nat.choose A l.val : ℝ) : ℂ) *
        (Real.cos (gamma * Real.sqrt m * t) : ℂ) ^ (A - l.val) *
        (Real.sin (gamma * Real.sqrt m * t) : ℂ) ^ l.val) ∧
    (∀ k l : Fin (A + 1),
      Filter.Tendsto
        (fun n : ℕ => ((Real.sqrt n : ℂ)⁻¹) * emissionTransfer A n gamma k l)
        Filter.atTop (nhds (leadingTransfer A 1 gamma k l))) := by
  refine ⟨?_, ?_⟩
  · intro l
    rw [p37_leading]
    unfold p37w
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast
    rfl
  · intro k l
    unfold emissionTransfer leadingTransfer
    by_cases h1 : k.val = l.val + 1
    · simp only [if_pos h1]
      have hc : (0 : ℝ) ≤ ((l.val : ℝ) + 1) * ((A : ℝ) - l.val) := by
        have : (l.val : ℝ) ≤ A := by exact_mod_cast (Nat.lt_succ_iff.mp l.isLt)
        have h0 : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _
        nlinarith
      have := p37_tend gamma _ ((l.val : ℝ) + 2) hc
      simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one]
      refine this.congr ?_
      intro n
      congr 4
      ring
    · by_cases h2 : l.val = k.val + 1
      · simp only [if_neg h1, if_pos h2]
        have hc : (0 : ℝ) ≤ ((k.val : ℝ) + 1) * ((A : ℝ) - k.val) := by
          have : (k.val : ℝ) ≤ A := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
          have h0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
          nlinarith
        have := p37_tend gamma _ ((k.val : ℝ) + 2) hc
        simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one]
        refine this.congr ?_
        intro n
        congr 4
        ring
      · simp only [if_neg h1, if_neg h2, mul_zero]
        exact tendsto_const_nhds
