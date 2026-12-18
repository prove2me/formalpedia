-- Prove2me | solution 1 for RamanujanNotebooks.entry_4_10
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:49:18.998375+00:00
-- url     : https://prove2.me/submissions/f29949ba-82b3-4287-b812-ad393622bd9f

import Mathlib

open Complex Filter Metric
open scoped Real Topology

noncomputable section

private lemma entire_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hf.differentiableOn)

-- At a common zero, divide both functions by z - a before taking their quotient.
private lemma extend_quotient {f d : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hd : Differentiable ℂ d) {s : Set ℂ}
    (h : ∀ a ∈ s, d a = 0 → deriv d a ≠ 0 ∧ f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g s ∧ ∀ z, d z ≠ 0 → g z = f z / d z := by
  classical
  let g := fun z => if d z = 0 then deriv f z / deriv d z else f z / d z
  refine ⟨g, ?_, fun z hz => if_neg hz⟩
  intro a ha
  apply DifferentiableAt.differentiableWithinAt
  by_cases da : d a = 0
  · obtain ⟨hne, fa⟩ := h a ha da
    have hs : dslope d a a ≠ 0 := by rwa [dslope_same]
    refine ((entire_dslope hf a a).div (entire_dslope hd a a) hs).congr_of_eventuallyEq ?_
    filter_upwards [(entire_dslope hd a a).continuousAt.eventually_ne hs] with z hz
    change g z = dslope f a z / dslope d a z
    by_cases hza : z = a
    · subst z
      simp only [g, da, if_true, dslope_same]
    have df : (z - a) * dslope f a z = f z := sub_smul_dslope_of_zero fa z
    have dd : (z - a) * dslope d a z = d z := sub_smul_dslope_of_zero da z
    have dz : d z ≠ 0 := dd ▸ mul_ne_zero (sub_ne_zero.mpr hza) hz
    simp only [g, if_neg dz]
    rw [← df, ← dd, mul_div_mul_left _ _ (sub_ne_zero.mpr hza)]
  · refine ((hf a).div (hd a) da).congr_of_eventuallyEq ?_
    filter_upwards [(hd a).continuousAt.eventually_ne da] with z hz
    exact if_neg hz

-- Subtract the principal parts using a common denominator. Zeros canceled by
-- the numerator need not occur in the finite list of poles.
private lemma circle_simple_quotient {ι : Type} (S : Finset ι) (a : ι → ℂ)
    (ha : Function.Injective a) {R : ℝ} (hR : 0 ≤ R) {f d : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hd : Differentiable ℂ d)
    (hb : ∀ z ∈ sphere (0 : ℂ) R, d z ≠ 0)
    (hp : ∀ i ∈ S, a i ∈ ball (0 : ℂ) R ∧ d (a i) = 0)
    (hz : ∀ z ∈ closedBall (0 : ℂ) R, d z = 0 →
      deriv d z ≠ 0 ∧ (f z = 0 ∨ ∃ i ∈ S, z = a i)) :
    (2 * (π : ℂ) * I)⁻¹ * circleIntegral (fun z => f z / d z) 0 R =
      ∑ i ∈ S, f (a i) / deriv d (a i) := by
  classical
  let c := fun i => f (a i) / deriv d (a i)
  let H := fun z => f z - ∑ i ∈ S, c i * dslope d (a i) z
  have hH : Differentiable ℂ H :=
    hf.sub (Differentiable.fun_sum fun i _ => (entire_dslope hd (a i)).const_mul (c i))
  have cancel : ∀ z ∈ closedBall (0 : ℂ) R, d z = 0 → deriv d z ≠ 0 ∧ H z = 0 := by
    intro z hzR dz
    obtain ⟨hne, hcover⟩ := hz z hzR dz
    refine ⟨hne, sub_eq_zero.mpr ?_⟩
    have off : ∀ i ∈ S, z ≠ a i → c i * dslope d (a i) z = 0 := by
      intro i hi hzi
      simp [dslope_of_ne _ hzi, slope_def_field, dz, (hp i hi).2]
    by_cases e : ∃ i ∈ S, z = a i
    · obtain ⟨i, hi, rfl⟩ := e
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => off j hj (ha.ne hji.symm)),
        dslope_same]
      exact (div_mul_cancel₀ _ hne).symm
    · rw [hcover.resolve_right e, Finset.sum_eq_zero (fun i hi =>
        off i hi (fun hzi => e ⟨i, hi, hzi⟩))]
  obtain ⟨g, hg, heq⟩ := extend_quotient hH hd cancel
  let P := fun i z => c i * (z - a i)⁻¹
  have hP : ∀ i ∈ S, CircleIntegrable (P i) 0 R := by
    intro i hi
    have h : CircleIntegrable (fun z => (z - a i)⁻¹) 0 R := by
      rw [circleIntegrable_sub_inv_iff, abs_of_nonneg hR]
      exact Or.inr (fun h => sphere_disjoint_ball.le_bot ⟨h, (hp i hi).1⟩)
    exact h.const_smul (a := c i)
  have boundary : Set.EqOn (fun z => f z / d z) (fun z => g z + ∑ i ∈ S, P i z)
      (sphere 0 R) := by
    intro z hzR
    have dn := hb z hzR
    have part : (∑ i ∈ S, c i * dslope d (a i) z) / d z = ∑ i ∈ S, P i z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne := sphere_disjoint_ball.ne_of_mem hzR (hp i hi).1
      rw [dslope_of_ne _ hne, slope_def_field, (hp i hi).2, sub_zero]
      dsimp [P]
      field_simp
    dsimp only [H] at heq ⊢
    rw [heq z dn, sub_div, part, sub_add_cancel]
  have gi := (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR
  rw [circleIntegral.integral_congr hR boundary,
    circleIntegral.integral_add gi (CircleIntegrable.fun_sum S hP),
    (hg.diffContOnCl_ball (Set.Subset.refl _)).circleIntegral_eq_zero hR, zero_add,
    circleIntegral.integral_fun_sum hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hnz : 2 * (π : ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  dsimp only [P, c]
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball (hp i hi).1,
    mul_comm (f (a i) / _), inv_mul_cancel_left₀ hnz]

-- Once R > ‖u‖, the disk cuts the ray u - k in an initial segment.
private def cut (u : ℂ) (R : ℝ) : ℕ :=
  ⌈u.re + Real.sqrt (R ^ 2 - u.im ^ 2)⌉₊

private lemma lt_cut {u : ℂ} {R : ℝ} (hu : ‖u‖ < R) (k : ℕ) :
    k < cut u R ↔ ‖u - k‖ < R := by
  have hR := (norm_nonneg _).trans hu.le
  have h : u.re < Real.sqrt (R ^ 2 - u.im ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [← sq_norm_sub_sq_im]
    exact sub_lt_sub_right ((sq_lt_sq₀ (norm_nonneg _) hR).mpr hu) _
  have hsq : ‖u - k‖ ^ 2 = (u.re - k) ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [pow_two]
  rw [cut, Nat.lt_ceil, ← sq_lt_sq₀ (norm_nonneg _) hR, hsq,
    ← lt_sub_iff_add_lt, ← sq_abs (u.re - k), ← Real.lt_sqrt (abs_nonneg _), abs_lt]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · intro e
    constructor <;> linarith
  · rintro ⟨e, _⟩
    linarith

private lemma tendsto_cut (u : ℂ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun j => cut u (r j)) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hr.eventually (eventually_gt_atTop ‖u‖),
    hr.eventually (eventually_gt_atTop ‖u - k‖)] with j hj hk
  exact ((lt_cut hj k).mpr hk).le

private lemma sin_pi_zero {z : ℂ} (hz : sin (π * z) = 0) : ∃ m : ℤ, z = m := by
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp hz
  rw [mul_comm (m : ℂ)] at hm
  exact ⟨m, mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hm⟩

private lemma sin_pi_nat (k : ℕ) : sin ((π : ℂ) * k) = 0 := by
  rw [mul_comm, sin_nat_mul_pi]

private def den (n z : ℂ) : ℂ := sin (π * z) * sin (π * (n - z))

private def weight (n z : ℂ) : ℂ :=
  (Gamma (z + 1))⁻¹ * (Gamma (n - z + 1))⁻¹

private def num (n : ℂ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((π : ℂ) * (cos (π * z) * cos (π * (n - z)) * weight n z * φ z))

private lemma entire_num (n : ℂ) {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) :
    Differentiable ℂ (num n φ) := by
  have hw : Differentiable ℂ (weight n) := by
    exact (differentiable_one_div_Gamma.comp
      (show Differentiable ℂ (fun z : ℂ => z + 1) by fun_prop)).mul
        (differentiable_one_div_Gamma.comp
          (show Differentiable ℂ (fun z : ℂ => n - z + 1) by fun_prop))
  unfold num
  fun_prop

private lemma den_deriv (n z : ℂ) :
    deriv (den n) z = π * (cos (π * z) * sin (π * (n - z)) -
      sin (π * z) * cos (π * (n - z))) := by
  have d₁ := ((hasDerivAt_id' z).const_mul (π : ℂ)).csin
  have d₂ := (((hasDerivAt_id' z).const_sub n).const_mul (π : ℂ)).csin
  exact (d₁.mul d₂).deriv.trans (by ring)

private lemma den_deriv_left {n z : ℂ} (hz : sin (π * z) = 0) :
    deriv (den n) z = π * sin (π * n) := by
  have h := sin_add (π * z) (π * (n - z))
  rw [← mul_add, add_sub_cancel, hz, zero_mul, zero_add] at h
  rw [den_deriv, hz, zero_mul, sub_zero, h]

private lemma den_deriv_right {n z : ℂ} (hz : sin (π * (n - z)) = 0) :
    deriv (den n) z = -(π * sin (π * n)) := by
  have h := sin_add (π * z) (π * (n - z))
  rw [← mul_add, add_sub_cancel, hz, mul_zero, add_zero] at h
  rw [den_deriv, hz, mul_zero, zero_sub, mul_neg, h]

private lemma num_at_zero {n z : ℂ} (φ : ℂ → ℂ) (hz : den n z = 0) :
    num n φ z = -((π : ℂ) * (cos (π * n) * weight n z * φ z)) := by
  have h := cos_add (π * z) (π * (n - z))
  unfold den at hz
  rw [← mul_add, add_sub_cancel, hz, sub_zero] at h
  rw [num, h]

private def binCoeff (n : ℂ) (k : ℕ) : ℂ :=
  (∏ i ∈ Finset.range k, (n - (i : ℂ))) / (k.factorial : ℂ)

private lemma weight_nat (n : ℂ) (k : ℕ) :
    weight n k = (Gamma (n + 1))⁻¹ * binCoeff n k := by
  have h : (Gamma (n - k + 1))⁻¹ =
      (∏ i ∈ Finset.range k, (n - (i : ℂ))) * (Gamma (n + 1))⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show n - (k + 1 : ℂ) + 1 = n - k by ring,
        one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, ih, Finset.prod_range_succ]
      ring
  rw [weight, Gamma_nat_eq_factorial, h, binCoeff, div_eq_mul_inv]
  ring

private def factor (n : ℂ) : ℂ :=
  cos (π * n) / sin (π * n) * (Gamma (n + 1))⁻¹

private lemma residue_left (n : ℂ) (φ : ℂ → ℂ) (k : ℕ) :
    num n φ k / deriv (den n) k = -(factor n * (binCoeff n k * φ k)) := by
  have hz : den n k = 0 := by rw [den, sin_pi_nat, zero_mul]
  rw [num_at_zero φ hz, den_deriv_left (sin_pi_nat k), neg_div,
    mul_div_mul_left _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), weight_nat, factor]
  ring

private lemma residue_right (n : ℂ) (φ : ℂ → ℂ) (k : ℕ) :
    num n φ (n - k) / deriv (den n) (n - k) = factor n * (binCoeff n k * φ (n - k)) := by
  have hs : sin (π * (n - (n - k))) = 0 := by rw [sub_sub_cancel, sin_pi_nat]
  have hz : den n (n - k) = 0 := by rw [den, hs, mul_zero]
  have hw : weight n (n - k) = weight n k := by
    unfold weight
    rw [sub_sub_cancel, mul_comm]
  rw [num_at_zero φ hz, den_deriv_right hs, neg_div_neg_eq,
    mul_div_mul_left _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), hw, weight_nat, factor]
  ring

private lemma pole_or_cancel {z : ℂ} (hz : sin (π * z) = 0) :
    (Gamma (z + 1))⁻¹ = 0 ∨ ∃ k : ℕ, z = k := by
  obtain ⟨m, rfl⟩ := sin_pi_zero hz
  cases m with
  | ofNat k => exact Or.inr ⟨k, by simp⟩
  | negSucc k =>
    left
    rw [Int.cast_negSucc, Nat.cast_succ, show -((k : ℂ) + 1) + 1 = -k by ring,
      Gamma_neg_nat_eq_zero, inv_zero]

private lemma den_boundary {n : ℂ} {R : ℝ} (hi : ∀ m : ℕ, R ≠ m)
    (hs : ∀ m : ℤ, R ≠ ‖n - m‖) : ∀ z ∈ sphere (0 : ℂ) R, den n z ≠ 0 := by
  intro z hz hd
  have hR := (mem_sphere_zero_iff_norm.mp hz).symm
  rcases mul_eq_zero.mp hd with h | h
  · obtain ⟨m, hm⟩ := sin_pi_zero h
    apply hi m.natAbs
    rw [hR, hm, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  · obtain ⟨m, hm⟩ := sin_pi_zero h
    apply hs m
    rw [hR, ← hm, sub_sub_cancel]

private lemma integral_formula {n : ℂ} (hn : sin (π * n) ≠ 0)
    {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {R : ℝ} (hR : 0 < R) (hnR : ‖n‖ < R)
    (hi : ∀ m : ℕ, R ≠ m) (hshift : ∀ m : ℤ, R ≠ ‖n - m‖) :
    (2 * (π : ℂ) * I)⁻¹ * circleIntegral (fun z => num n φ z / den n z) 0 R =
      factor n * ((∑ k ∈ Finset.range (cut n R), binCoeff n k * φ (n - k)) -
        ∑ k ∈ Finset.range (cut 0 R), binCoeff n k * φ k) := by
  let S := (Finset.range (cut 0 R)).disjSum (Finset.range (cut n R))
  let a : ℕ ⊕ ℕ → ℂ := Sum.elim (fun k => k) (fun k => n - k)
  have ha : Function.Injective a := by
    refine Sum.elim_injective.mpr ⟨Nat.cast_injective,
      sub_right_injective.comp Nat.cast_injective, ?_⟩
    intro k l h
    apply hn
    have e : n = ((k + l : ℕ) : ℂ) := by
      rw [Nat.cast_add, h, sub_add_cancel]
    rw [e, sin_pi_nat]
  have hcut (k : ℕ) : k < cut 0 R ↔ ‖(k : ℂ)‖ < R := by
    simpa only [zero_sub, norm_neg] using lt_cut (u := 0) (by simpa using hR) k
  have hp : ∀ i ∈ S, a i ∈ ball (0 : ℂ) R ∧ den n (a i) = 0 := by
    rintro (k | k) hk
    · have h := Finset.mem_range.mp (Finset.inl_mem_disjSum.mp hk)
      exact ⟨mem_ball_zero_iff.mpr ((hcut k).mp h), by simp [a, den, sin_pi_nat]⟩
    · have h := Finset.mem_range.mp (Finset.inr_mem_disjSum.mp hk)
      exact ⟨mem_ball_zero_iff.mpr ((lt_cut hnR k).mp h), by simp [a, den, sin_pi_nat]⟩
  have hb := den_boundary hi hshift
  have hz : ∀ z ∈ closedBall (0 : ℂ) R, den n z = 0 →
      deriv (den n) z ≠ 0 ∧ (num n φ z = 0 ∨ ∃ i ∈ S, z = a i) := by
    intro z hzR hd
    have hlt : ‖z‖ < R := (mem_closedBall_zero_iff.mp hzR).lt_of_ne fun e =>
      hb z (mem_sphere_zero_iff_norm.mpr e) hd
    have hne := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
    rcases mul_eq_zero.mp hd with h | h
    · refine ⟨by rw [den_deriv_left h]; exact hne, ?_⟩
      rcases pole_or_cancel h with hc | ⟨k, rfl⟩
      · left
        simp [num, weight, hc]
      · exact Or.inr ⟨Sum.inl k, Finset.inl_mem_disjSum.mpr
          (Finset.mem_range.mpr ((hcut k).mpr hlt)), rfl⟩
    · refine ⟨by rw [den_deriv_right h]; exact neg_ne_zero.mpr hne, ?_⟩
      rcases pole_or_cancel h with hc | ⟨k, hk⟩
      · left
        simp [num, weight, hc]
      · have he : z = n - k := by rw [← hk, sub_sub_cancel]
        rw [he] at hlt
        exact Or.inr ⟨Sum.inr k, Finset.inr_mem_disjSum.mpr
          (Finset.mem_range.mpr ((lt_cut hnR k).mpr hlt)), he⟩
  have hd : Differentiable ℂ (den n) := by unfold den; fun_prop
  rw [circle_simple_quotient S a ha hR.le (entire_num n hφ) hd hb hp hz]
  simp only [S, Finset.sum_disjSum, a, Sum.elim_inl, Sum.elim_inr, residue_left,
    residue_right, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private lemma integrand_eq (n : ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    (π : ℂ) * φ z * (cos (π * z) / sin (π * z)) *
      (cos (π * (z - n)) / sin (π * (z - n))) / (Gamma (z + 1) * Gamma (n - z + 1)) =
      num n φ z / den n z := by
  rw [show z - n = -(n - z) by ring, mul_neg, cos_neg, sin_neg, div_neg]
  simp only [num, weight, den, div_eq_mul_inv, mul_inv]
  ring

theorem solution(n : ℂ) (hn : ∀ m : ℤ, 2 * n ≠ (m : ℂ)) (φ : ℂ → ℂ)
    (hφ : Differentiable ℂ φ) (r : ℕ → ℝ)
    (hr0 : ∀ j : ℕ, 0 < r j) (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hint : ∀ j m : ℕ, r j ≠ (m : ℝ)) (hshift : ∀ (j : ℕ) (m : ℤ), r j ≠ ‖n - (m : ℂ)‖)
    (hI : Filter.Tendsto
      (fun j : ℕ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun z : ℂ => (Real.pi : ℂ) * φ z *
          (Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)) *
          (Complex.cos ((Real.pi : ℂ) * (z - n)) / Complex.sin ((Real.pi : ℂ) * (z - n))) /
          (Complex.Gamma (z + 1) * Complex.Gamma (n - z + 1))) 0 (r j))
      Filter.atTop (nhds 0))
    (s t : ℂ)
    (hs : Filter.Tendsto
      (fun K : ℕ => ∑ k ∈ Finset.range K,
        (∏ i ∈ Finset.range k, (n - (i : ℂ))) / (k.factorial : ℂ) * φ (k : ℂ))
      Filter.atTop (nhds s))
    (ht : Filter.Tendsto
      (fun K : ℕ => ∑ k ∈ Finset.range K,
        (∏ i ∈ Finset.range k, (n - (i : ℂ))) / (k.factorial : ℂ) * φ (n - (k : ℂ)))
      Filter.atTop (nhds t)) :
    s = t := by
  have h2 : sin (π * (2 * n)) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := sin_pi_zero h
    exact hn m hm
  rw [show (π : ℂ) * (2 * n) = 2 * (π * n) by ring, sin_two_mul] at h2
  obtain ⟨hsin, hcos⟩ := mul_ne_zero_iff.mp h2
  have hn' := (mul_ne_zero_iff.mp hsin).2
  have hg : Gamma (n + 1) ≠ 0 := by
    apply Gamma_ne_zero
    intro k hk
    apply hn (-(2 * ((k : ℤ) + 1)))
    push_cast
    linear_combination 2 * hk
  have hfac : factor n ≠ 0 := mul_ne_zero (div_ne_zero hcos hn') (inv_ne_zero hg)
  simp_rw [integrand_eq] at hI
  have hlim := ((ht.comp (tendsto_cut n hr)).sub
    (hs.comp (tendsto_cut 0 hr))).const_mul (factor n)
  have heq : factor n * (t - s) = 0 := by
    refine tendsto_nhds_unique hlim (hI.congr' ?_)
    filter_upwards [hr.eventually (eventually_gt_atTop ‖n‖)] with j hj
    exact integral_formula hn' hφ (hr0 j) hj (hint j) (hshift j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hfac)).symm
