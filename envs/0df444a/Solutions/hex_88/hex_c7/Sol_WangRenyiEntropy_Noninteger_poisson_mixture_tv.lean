-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.poisson_mixture_tv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:54:37.505052+00:00
-- url     : https://prove2.me/submissions/a7ed1c06-70ba-40e5-b8f7-1793c78c697c

import Mathlib
import Definitions.hex_35.hex_81.Def_WangRenyiEntropy_Noninteger_MomentModel

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace PMTVAux

noncomputable def Sx (N : ℕ) (y : ℝ) : ℝ := ∑ m ∈ range N, (-y) ^ m / (m.factorial : ℝ)
noncomputable def Rx (N : ℕ) (y : ℝ) : ℝ := Real.exp (-y) - Sx N y
noncomputable def phi (N : ℕ) (y : ℝ) : ℝ := (-1) ^ N * Rx N y

lemma hasDerivAt_Sx (N : ℕ) (y : ℝ) : HasDerivAt (Sx (N + 1)) (-Sx N y) y := by
  unfold Sx
  have h : ∀ m ∈ range (N + 1), HasDerivAt (fun y : ℝ => (-y) ^ m / (m.factorial : ℝ))
      ((m : ℝ) * (-y) ^ (m - 1) * (-1) / (m.factorial : ℝ)) y := by
    intro m _
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) y := (hasDerivAt_id y).neg
    exact (h1.pow m).div_const _
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  · rw [eq_comm, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.add_sub_cancel]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

lemma hasDerivAt_Rx (N : ℕ) (y : ℝ) : HasDerivAt (Rx (N + 1)) (-Rx N y) y := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
    (Real.hasDerivAt_exp (-y)).comp y ((hasDerivAt_id y).neg)
  exact (he.sub (hasDerivAt_Sx N y)).congr_deriv (by unfold Rx; ring)

lemma hasDerivAt_phi (N : ℕ) (y : ℝ) : HasDerivAt (phi (N + 1)) (phi N y) y := by
  exact ((hasDerivAt_Rx N y).const_mul ((-1 : ℝ) ^ (N + 1))).congr_deriv
    (by unfold phi; rw [pow_succ]; ring)

lemma phi_zero_at (N : ℕ) : phi (N + 1) 0 = 0 := by
  simp [phi, Rx, Sx, Finset.sum_range_succ']

lemma phi_bounds (N : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ phi N y ∧ phi N y ≤ y ^ N / (N.factorial : ℝ) := by
  induction N with
  | zero =>
    intro y hy
    simp only [phi, Rx, Sx, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ N ih =>
    have hcont : Continuous (phi (N + 1)) :=
      continuous_iff_continuousAt.2 fun y => (hasDerivAt_phi N y).continuousAt
    have hmono : MonotoneOn (phi (N + 1)) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.continuousOn
        (f' := phi N)
      · intro x _; exact (hasDerivAt_phi N x).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (ih x (le_of_lt hx)).1
    let h : ℝ → ℝ := fun y => y ^ (N + 1) / ((N + 1).factorial : ℝ) - phi (N + 1) y
    have hderh : ∀ y, HasDerivAt h (y ^ N / (N.factorial : ℝ) - phi N y) y := by
      intro y
      have h1 := ((hasDerivAt_pow (N + 1) y).div_const ((N + 1).factorial : ℝ)).sub
        (hasDerivAt_phi N y)
      refine h1.congr_deriv ?_
      rw [Nat.factorial_succ]
      have : (N.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hcont2 : Continuous h :=
      continuous_iff_continuousAt.2 fun y => (hderh y).continuousAt
    have hmono2 : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont2.continuousOn
      · intro x _; exact (hderh x).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have := (ih x (le_of_lt hx)).2
        linarith
    intro y hy
    have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 le_rfl
    have hy' : y ∈ Set.Ici (0 : ℝ) := hy
    constructor
    · have := hmono h0 hy' hy
      rwa [phi_zero_at] at this
    · have := hmono2 h0 hy' hy
      simp only [h, phi_zero_at] at this
      simp at this
      linarith

variable {M : ℝ}

lemma ae_mem (ν : WangRenyiEntropy.Noninteger.BoundedLaw M) :
    ∀ᵐ x ∂(ν.law : Measure ℝ), x ∈ Set.Icc 0 M := by
  rw [ae_iff]
  change (ν.law : Measure ℝ) (Set.Icc 0 M)ᶜ = 0
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), ν.supported, measure_univ, tsub_self]

lemma integ (ν : WangRenyiEntropy.Noninteger.BoundedLaw M) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f (ν.law : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_mem ν] with x hx
  exact hC x hx

noncomputable def g (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(max x 0)) * (max x 0) ^ j / (j.factorial : ℝ)

lemma g_nonneg (j : ℕ) (x : ℝ) : 0 ≤ g j x := by
  unfold g; have : 0 ≤ max x 0 := le_max_right _ _; positivity

lemma g_cont (j : ℕ) : Continuous (g j) := by unfold g; fun_prop

lemma mass_toReal (ν : WangRenyiEntropy.Noninteger.BoundedLaw M) (j : ℕ) :
    (WangRenyiEntropy.Noninteger.mixtureMass ν j).toReal = ∫ x, g j x ∂(ν.law : Measure ℝ) := by
  unfold WangRenyiEntropy.Noninteger.mixtureMass
  have : ∀ x : ℝ, (poissonMeasure (Real.toNNReal x)) {j} = ENNReal.ofReal (g j x) := by
    intro x
    rw [poissonMeasure_singleton, Real.coe_toNNReal']
    rfl
  simp_rw [this]
  rw [← ofReal_integral_eq_lintegral_ofReal (integ ν _ (g_cont j))
    (Filter.Eventually.of_forall (g_nonneg j)), ENNReal.toReal_ofReal]
  exact integral_nonneg (g_nonneg j)

lemma mom_eq (ν₀ ν₁ : WangRenyiEntropy.Noninteger.BoundedLaw M) (L : ℕ)
    (hmatch : WangRenyiEntropy.Noninteger.MomentMatching L ν₀ ν₁) (l : ℕ) (hl : l ≤ L) :
    ∫ x, (max x 0) ^ l ∂(ν₀.law : Measure ℝ) = ∫ x, (max x 0) ^ l ∂(ν₁.law : Measure ℝ) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp
  · have key : ∀ ν : WangRenyiEntropy.Noninteger.BoundedLaw M,
        ∫ x, (max x 0) ^ l ∂(ν.law : Measure ℝ) = WangRenyiEntropy.Noninteger.moment ν l := by
      intro ν
      unfold WangRenyiEntropy.Noninteger.moment
      apply integral_congr_ae
      filter_upwards [ae_mem ν] with x hx
      rw [max_eq_left hx.1]
      exact (Real.rpow_natCast x l).symm
    rw [key, key]
    exact hmatch l h hl


lemma phi_cont (N : ℕ) : Continuous (phi N) := by unfold phi Rx Sx; fun_prop

lemma bound01 (ν : WangRenyiEntropy.Noninteger.BoundedLaw M) (f : ℝ → ℝ) (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) (B : ℝ) (hB : ∀ x ∈ Set.Icc 0 M, f x ≤ B) :
    0 ≤ ∫ x, f x ∂(ν.law : Measure ℝ) ∧ ∫ x, f x ∂(ν.law : Measure ℝ) ≤ B := by
  refine ⟨integral_nonneg hnn, ?_⟩
  have h := integral_mono_ae (integ ν f hf) (integrable_const B)
    (by filter_upwards [ae_mem ν] with x hx; exact hB x hx)
  simpa using h

lemma diff_small (ν₀ ν₁ : WangRenyiEntropy.Noninteger.BoundedLaw M) (L : ℕ)
    (hmatch : WangRenyiEntropy.Noninteger.MomentMatching L ν₀ ν₁) (_hM : 0 ≤ M) (j : ℕ) (hj : j ≤ L) :
    |∫ x, g j x ∂(ν₀.law : Measure ℝ) - ∫ x, g j x ∂(ν₁.law : Measure ℝ)| ≤
      M ^ (L + 1) / (((L + 1 - j).factorial : ℝ) * (j.factorial : ℝ)) := by
  set N := L + 1 - j with hN
  have hjN : j + N = L + 1 := by omega
  let P : ℝ → ℝ := fun x => ∑ m ∈ range N,
    ((-1) ^ m / ((m.factorial : ℝ) * (j.factorial : ℝ))) * (max x 0) ^ (j + m)
  let W : ℝ → ℝ := fun x => (max x 0) ^ j / (j.factorial : ℝ) * phi N (max x 0)
  have hdecomp : ∀ x, g j x = P x + (-1) ^ N * W x := by
    intro x
    simp only [g, P, W, phi, Rx]
    set y := max x 0
    have hsq : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
    have hsum : ∑ m ∈ range N, ((-1) ^ m / ((m.factorial : ℝ) * (j.factorial : ℝ))) * y ^ (j + m)
        = y ^ j / (j.factorial : ℝ) * Sx N y := by
      unfold Sx
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      rw [neg_pow, pow_add]
      field_simp
      ring
    rw [hsum]
    linear_combination (-(y ^ j / (j.factorial : ℝ)) * (Real.exp (-y) - Sx N y)) * hsq
  have hPc : Continuous P := by
    simp only [P]; exact continuous_finsetSum _ fun m _ => by fun_prop
  have hWc : Continuous W := by
    simp only [W]; exact Continuous.mul (by fun_prop) ((phi_cont N).comp (by fun_prop))
  have hint : ∀ ν : WangRenyiEntropy.Noninteger.BoundedLaw M,
      ∫ x, g j x ∂(ν.law : Measure ℝ) = ∫ x, P x ∂(ν.law : Measure ℝ) +
        (-1) ^ N * ∫ x, W x ∂(ν.law : Measure ℝ) := by
    intro ν
    rw [show g j = fun x => P x + (-1) ^ N * W x from funext hdecomp,
      integral_add (integ ν P hPc) ((integ ν W hWc).const_mul _), integral_const_mul]
  have hPeq : ∫ x, P x ∂(ν₀.law : Measure ℝ) = ∫ x, P x ∂(ν₁.law : Measure ℝ) := by
    simp only [P]
    rw [integral_finsetSum _ (fun m _ => integ ν₀ _ (by fun_prop)),
      integral_finsetSum _ (fun m _ => integ ν₁ _ (by fun_prop))]
    refine sum_congr rfl fun m hm => ?_
    rw [integral_const_mul, integral_const_mul,
      mom_eq ν₀ ν₁ L hmatch (j + m) (by simp at hm; omega)]
  have hWnn : ∀ x, 0 ≤ W x := by
    intro x
    have hy : 0 ≤ max x 0 := le_max_right _ _
    have := (phi_bounds N (max x 0) hy).1
    simp only [W]; positivity
  have hWB : ∀ x ∈ Set.Icc 0 M, W x ≤ M ^ (L + 1) / ((N.factorial : ℝ) * (j.factorial : ℝ)) := by
    intro x hx
    simp only [W]
    rw [max_eq_left hx.1]
    have h1 := (phi_bounds N x hx.1).2
    have hxj : 0 ≤ x ^ j / (j.factorial : ℝ) := by have := hx.1; positivity
    calc x ^ j / (j.factorial : ℝ) * phi N x ≤ x ^ j / (j.factorial : ℝ) * (x ^ N / (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hxj
      _ = x ^ (L + 1) / ((N.factorial : ℝ) * (j.factorial : ℝ)) := by
          rw [← hjN, pow_add]; ring
      _ ≤ M ^ (L + 1) / ((N.factorial : ℝ) * (j.factorial : ℝ)) := by
          gcongr; exact hx.1; exact hx.2
  obtain ⟨a0, b0⟩ := bound01 ν₀ W hWc hWnn _ hWB
  obtain ⟨a1, b1⟩ := bound01 ν₁ W hWc hWnn _ hWB
  rw [hint, hint, hPeq]
  have : ∫ x, P x ∂(ν₁.law : Measure ℝ) + (-1) ^ N * ∫ x, W x ∂(ν₀.law : Measure ℝ) -
      (∫ x, P x ∂(ν₁.law : Measure ℝ) + (-1) ^ N * ∫ x, W x ∂(ν₁.law : Measure ℝ)) =
      (-1) ^ N * (∫ x, W x ∂(ν₀.law : Measure ℝ) - ∫ x, W x ∂(ν₁.law : Measure ℝ)) := by ring
  rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma tail_small (ν₀ ν₁ : WangRenyiEntropy.Noninteger.BoundedLaw M) (j : ℕ) :
    |∫ x, g j x ∂(ν₀.law : Measure ℝ) - ∫ x, g j x ∂(ν₁.law : Measure ℝ)| ≤
      M ^ j / (j.factorial : ℝ) := by
  have hB : ∀ x ∈ Set.Icc 0 M, g j x ≤ M ^ j / (j.factorial : ℝ) := by
    intro x hx
    simp only [g]
    rw [max_eq_left hx.1]
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    have hxj : 0 ≤ x ^ j := pow_nonneg hx.1 j
    calc Real.exp (-x) * x ^ j / (j.factorial : ℝ) ≤ 1 * x ^ j / (j.factorial : ℝ) := by
          gcongr
      _ ≤ M ^ j / (j.factorial : ℝ) := by rw [one_mul]; gcongr; exact hx.1; exact hx.2
  obtain ⟨a0, b0⟩ := bound01 ν₀ (g j) (g_cont j) (g_nonneg j) _ hB
  obtain ⟨a1, b1⟩ := bound01 ν₁ (g j) (g_cont j) (g_nonneg j) _ hB
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end PMTVAux

open WangRenyiEntropy.Noninteger PMTVAux

theorem solution (M : ℝ) (hM : 0 ≤ M) (L : ℕ) (hL : 1 ≤ L)
    (ν₀ ν₁ : BoundedLaw M) (hmatch : MomentMatching L ν₀ ν₁)
    (hlarge : 2 * Real.exp 1 * M < (L : ℝ)) :
    mixtureTV ν₀ ν₁ ≤ ENNReal.ofReal ((2 * Real.exp 1 * M / L) ^ L) := by
  set B : ℝ := M ^ (L + 1) / ((L + 1).factorial : ℝ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hM2 : 2 * M ≤ L := by nlinarith
  let c : ℕ → ℝ := fun j => if j ≤ L then B * ((L + 1).choose j : ℝ) else B * (1 / 2) ^ (j - (L + 1))
  have hc0 : ∀ j, 0 ≤ c j := by intro j; simp only [c]; split_ifs <;> positivity
  have hshift : (fun k => c (k + (L + 1))) = fun k => B * (1 / 2) ^ k := by
    funext k; simp only [c]; rw [if_neg (by omega), Nat.add_sub_cancel]
  have hD : ∀ j, |(mixtureMass ν₀ j).toReal - (mixtureMass ν₁ j).toReal| ≤ c j := by
    intro j
    rw [mass_toReal, mass_toReal]
    simp only [c]
    split_ifs with hj
    · refine (diff_small ν₀ ν₁ L hmatch hM j hj).trans (le_of_eq ?_)
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hj)
      rw [hBdef, ← h]
      push_cast
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      have : ((L + 1 - j).factorial : ℝ) ≠ 0 := by positivity
      have : ((L + 1).choose j : ℝ) ≠ 0 := by
        have := Nat.choose_pos (Nat.le_succ_of_le hj); positivity
      field_simp
    · push Not at hj
      refine (tail_small ν₀ ν₁ j).trans ?_
      obtain ⟨k, rfl⟩ : ∃ k, j = k + (L + 1) := ⟨j - (L + 1), by omega⟩
      rw [Nat.add_sub_cancel]
      have hf := @Nat.factorial_mul_pow_le_factorial (L + 1) k
      have hf' : ((L + 1).factorial : ℝ) * ((L : ℝ) + 2) ^ k ≤ ((k + (L + 1)).factorial : ℝ) := by
        rw [add_comm k]
        have : ((L + 1 + 1) : ℕ) = L + 2 := rfl
        exact_mod_cast hf
      calc M ^ (k + (L + 1)) / ((k + (L + 1)).factorial : ℝ)
          ≤ M ^ (k + (L + 1)) / (((L + 1).factorial : ℝ) * ((L : ℝ) + 2) ^ k) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hf'
        _ = B * (M / ((L : ℝ) + 2)) ^ k := by
            rw [hBdef, pow_add, div_pow]
            have : ((L + 1).factorial : ℝ) ≠ 0 := by positivity
            have : ((L : ℝ) + 2) ^ k ≠ 0 := by positivity
            field_simp
        _ ≤ B * (1 / 2) ^ k := by
            have hq : M / ((L : ℝ) + 2) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq k) hB0
  have hsumm : Summable c := by
    rw [← summable_nat_add_iff (L + 1), hshift]
    exact summable_geometric_two.mul_left B
  have htsum : ∑' j, c j ≤ B * 2 ^ (L + 2) := by
    rw [← hsumm.sum_add_tsum_nat_add (L + 1)]
    have h1 : ∑ i ∈ range (L + 1), c i ≤ B * 2 ^ (L + 1) := by
      have : ∑ i ∈ range (L + 1), c i = B * ∑ i ∈ range (L + 1), ((L + 1).choose i : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        simp only [c]
        rw [if_pos (by simp at hi; omega)]
      rw [this]
      gcongr
      have h2 : ∑ i ∈ range (L + 1 + 1), ((L + 1).choose i : ℝ) = 2 ^ (L + 1) := by
        exact_mod_cast Nat.sum_range_choose (L + 1)
      rw [← h2, Finset.sum_range_succ _ (L + 1)]
      have : (0 : ℝ) ≤ ((L + 1).choose (L + 1) : ℝ) := by positivity
      linarith
    have h2 : ∑' i, c (i + (L + 1)) = B * 2 := by
      rw [show (fun i => c (i + (L + 1))) = _ from hshift, tsum_mul_left, tsum_geometric_two]
    rw [h2]
    have : (2 : ℝ) ≤ 2 ^ (L + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : B * 2 ≤ B * 2 ^ (L + 1) := mul_le_mul_of_nonneg_left this hB0
    calc ∑ i ∈ range (L + 1), c i + B * 2 ≤ B * 2 ^ (L + 1) + B * 2 ^ (L + 1) := by linarith
      _ = B * 2 ^ (L + 2) := by ring
  have hfinal : B * 2 ^ (L + 1) ≤ (2 * Real.exp 1 * M / L) ^ L := by
    have hfac : (L : ℝ) ^ L / (L.factorial : ℝ) ≤ Real.exp L :=
      Real.pow_div_factorial_le_exp (x := (L : ℝ)) hLpos.le L
    have hLf : (0 : ℝ) < L.factorial := by positivity
    have eq1 : B * 2 ^ (L + 1) = (2 * M) ^ L / (L.factorial : ℝ) * (2 * M / ((L : ℝ) + 1)) := by
      rw [hBdef, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hq : 2 * M / ((L : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have ht : 0 ≤ (2 * M) ^ L / (L.factorial : ℝ) := by positivity
    have h2 : (2 * M) ^ L / (L.factorial : ℝ) ≤ (2 * Real.exp 1 * M / L) ^ L := by
      have : (2 * Real.exp 1 * M / L) ^ L = (2 * M) ^ L * Real.exp L / (L : ℝ) ^ L := by
        rw [div_pow, show 2 * Real.exp 1 * M = (2 * M) * Real.exp 1 by ring, mul_pow,
          ← Real.exp_nat_mul, mul_one]
      rw [this, div_le_div_iff₀ hLf (by positivity)]
      have h3 : (L : ℝ) ^ L ≤ Real.exp L * L.factorial := by
        rwa [div_le_iff₀ hLf] at hfac
      have h4 : 0 ≤ (2 * M) ^ L := by positivity
      calc (2 * M) ^ L * (L : ℝ) ^ L ≤ (2 * M) ^ L * (Real.exp L * L.factorial) :=
            mul_le_mul_of_nonneg_left h3 h4
        _ = (2 * M) ^ L * Real.exp L * L.factorial := by ring
    rw [eq1]
    calc (2 * M) ^ L / (L.factorial : ℝ) * (2 * M / ((L : ℝ) + 1))
        ≤ (2 * M) ^ L / (L.factorial : ℝ) := mul_le_of_le_one_right ht hq
      _ ≤ _ := h2
  unfold mixtureTV
  calc (1 / 2 : ℝ≥0∞) * ∑' j : ℕ, ENNReal.ofReal |(mixtureMass ν₀ j).toReal - (mixtureMass ν₁ j).toReal|
      ≤ (1 / 2 : ℝ≥0∞) * ∑' j : ℕ, ENNReal.ofReal (c j) := by
        gcongr with j
        exact hD j
    _ = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (∑' j, c j) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hc0 hsumm]
    _ ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (B * 2 ^ (L + 2)) := by
        gcongr
    _ = ENNReal.ofReal (B * 2 ^ (L + 1)) := by
        rw [show B * 2 ^ (L + 1) = (B * 2 ^ (L + 2)) / 2 by rw [pow_succ]; ring,
          ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, one_div, ENNReal.div_eq_inv_mul]
    _ ≤ ENNReal.ofReal ((2 * Real.exp 1 * M / L) ^ L) := ENNReal.ofReal_le_ofReal hfinal
