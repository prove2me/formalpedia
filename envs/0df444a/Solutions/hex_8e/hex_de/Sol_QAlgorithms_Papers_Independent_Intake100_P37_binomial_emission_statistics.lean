-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P37.binomial_emission_statistics
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:28:46.211106+00:00
-- url     : https://prove2.me/submissions/17b35685-6410-4f9f-a72b-eef31a117902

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


theorem p37_prob (A m : ℕ) (gamma t : ℝ) (l : Fin (A + 1)) :
    leadingProbability A m gamma t l =
      (Nat.choose A l.val : ℝ) * (Real.cos (gamma * Real.sqrt m * t) ^ 2) ^ (A - l.val) *
        (Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ l.val := by
  have e : leadingAmplitude A m gamma t l =
      (-Complex.I) ^ l.val * (Real.sqrt (Nat.choose A l.val : ℝ) : ℂ) *
        (Real.cos (gamma * Real.sqrt m * t) : ℂ) ^ (A - l.val) *
        (Real.sin (gamma * Real.sqrt m * t) : ℂ) ^ l.val := by
    rw [p37_leading]
    unfold p37w
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast
    rfl
  unfold leadingProbability
  rw [e]
  simp only [map_mul, map_pow, Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul,
    Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

theorem p37_mean (A : ℕ) (x y : ℝ) :
    (∑ l ∈ Finset.range (A + 1), (l : ℝ) * ((Nat.choose A l : ℝ) * y ^ (A - l) * x ^ l)) =
      A * x * (x + y) ^ (A - 1) := by
  rcases A with _ | n
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have h := Nat.add_one_mul_choose_eq n j
    have h' : ((n : ℝ) + 1) * (n.choose j : ℝ) = ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast h
    have e : n + 1 - (j + 1) = n - j := by omega
    rw [e]
    push_cast
    linear_combination (-(y ^ (n - j) * x ^ (j + 1))) * h'

theorem solution (A m : ℕ) (hm : 1 ≤ m) (gamma : ℝ) :
    (∀ t : ℝ, ∀ l : Fin (A + 1),
      leadingProbability A m gamma t l =
        (Nat.choose A l.val : ℝ) * Real.cos (gamma * Real.sqrt m * t) ^ (2 * (A - l.val)) *
          Real.sin (gamma * Real.sqrt m * t) ^ (2 * l.val) ∧
      leadingProbability A m gamma t l =
        (Nat.choose A l.val : ℝ) *
          (1 - Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ (A - l.val) *
          (Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ l.val) ∧
    (∀ t : ℝ, (∑ l : Fin (A + 1), leadingProbability A m gamma t l) = 1 ∧
      (∑ l : Fin (A + 1), (l.val : ℝ) * leadingProbability A m gamma t l) =
        A * Real.sin (gamma * Real.sqrt m * t) ^ 2) ∧
    (∀ l : Fin (A + 1),
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun t : ℝ => leadingProbability A m gamma t l)
        (fun t : ℝ => t ^ (2 * l.val))) := by
  have hcs : ∀ θ : ℝ, Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    intro θ; have := Real.sin_sq_add_cos_sq θ; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t l
    rw [p37_prob]
    refine ⟨?_, ?_⟩
    · rw [pow_mul, pow_mul]
    · rw [hcs]
  · intro t
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => (Nat.choose A n : ℝ) *
          (1 - Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ (A - n) *
          (Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ n := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n : ℕ => (n : ℝ) * f n := ⟨_, rfl⟩
    have hP : ∀ l : Fin (A + 1), leadingProbability A m gamma t l = f l.val := by
      intro l; rw [p37_prob, hcs, hf]
    have hP2 : ∀ l : Fin (A + 1), (l.val : ℝ) * leadingProbability A m gamma t l = g l.val := by
      intro l; rw [hP l, hg]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl (fun l _ => hP l), Fin.sum_univ_eq_sum_range f (A + 1), hf]
      have h := add_pow (Real.sin (gamma * Real.sqrt m * t) ^ 2)
        (1 - Real.sin (gamma * Real.sqrt m * t) ^ 2) A
      rw [show Real.sin (gamma * Real.sqrt m * t) ^ 2 +
        (1 - Real.sin (gamma * Real.sqrt m * t) ^ 2) = 1 by ring, one_pow] at h
      refine Eq.trans ?_ h.symm
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    · rw [Finset.sum_congr rfl (fun l _ => hP2 l), Fin.sum_univ_eq_sum_range g (A + 1), hg, hf]
      simp only []
      rw [p37_mean]
      rw [show Real.sin (gamma * Real.sqrt m * t) ^ 2 +
        (1 - Real.sin (gamma * Real.sqrt m * t) ^ 2) = 1 by ring, one_pow, mul_one]
  · intro l
    refine Asymptotics.IsBigO.of_bound ((Nat.choose A l.val : ℝ) *
      ((gamma * Real.sqrt m) ^ 2) ^ l.val) (Filter.Eventually.of_forall ?_)
    intro t
    rw [p37_prob]
    have hc1 : (Real.cos (gamma * Real.sqrt m * t) ^ 2) ^ (A - l.val) ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _)
    have hc0 : 0 ≤ (Real.cos (gamma * Real.sqrt m * t) ^ 2) ^ (A - l.val) :=
      pow_nonneg (sq_nonneg _) _
    have hs1 : (Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ l.val ≤
        ((gamma * Real.sqrt m * t) ^ 2) ^ l.val :=
      pow_le_pow_left₀ (sq_nonneg _) Real.sin_sq_le_sq _
    have hs0 : 0 ≤ (Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ l.val :=
      pow_nonneg (sq_nonneg _) _
    have hC : (0 : ℝ) ≤ (Nat.choose A l.val : ℝ) := Nat.cast_nonneg _
    have hnorm : ‖t ^ (2 * l.val)‖ = (t ^ 2) ^ l.val := by
      rw [pow_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hC hc0) hs0)]
    have e : (Nat.choose A l.val : ℝ) * ((gamma * Real.sqrt m) ^ 2) ^ l.val * (t ^ 2) ^ l.val =
        (Nat.choose A l.val : ℝ) * 1 * ((gamma * Real.sqrt m * t) ^ 2) ^ l.val := by
      rw [mul_pow (gamma * Real.sqrt m) t 2, mul_pow]; ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc1 hC) hs1 hs0 (by simp)
