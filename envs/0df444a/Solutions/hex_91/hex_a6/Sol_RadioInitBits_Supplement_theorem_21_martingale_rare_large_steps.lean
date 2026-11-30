-- Prove2me | solution 1 for RadioInitBits.Supplement.theorem_21_martingale_rare_large_steps
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:00:50.250716+00:00
-- url     : https://prove2.me/submissions/cd31337d-8318-4adc-87be-86689db58ce8

import Mathlib

set_option autoImplicit false

open MeasureTheory

private lemma exp_le_cosh_add_sinh {b lam x : ℝ} (hb : 0 < b) (hx : |x| ≤ b) :
    Real.exp (lam * x) ≤ Real.cosh (lam * b) + (Real.sinh (lam * b) / b) * x := by
  have hx' : -b ≤ x ∧ x ≤ b := abs_le.mp hx
  let t₁ : ℝ := (b + x) / (2 * b)
  let t₂ : ℝ := (b - x) / (2 * b)
  have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (by linarith)
  have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) (by linarith)
  have ht12 : t₁ + t₂ = 1 := by
    dsimp [t₁, t₂]; field_simp [hb.ne']; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (lam * b)) (Set.mem_univ (-(lam * b))) ht₁ ht₂ ht12
  have hpt : t₁ • (lam * b) + t₂ • (-(lam * b)) = lam * x := by
    simp only [smul_eq_mul, t₁, t₂]
    field_simp [hb.ne']; ring
  have hrhs : t₁ • Real.exp (lam * b) + t₂ • Real.exp (-(lam * b)) =
      Real.cosh (lam * b) + (Real.sinh (lam * b) / b) * x := by
    simp only [smul_eq_mul, t₁, t₂, Real.cosh_eq, Real.sinh_eq]
    field_simp [hb.ne']; ring
  rw [hpt, hrhs] at hconv
  exact hconv

private lemma cosh_le_exp_sq_div_two (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    let h : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hh_deriv : ∀ u : ℝ, HasDerivAt h (u * Real.sinh u) u := fun u => by
      have hd1 : HasDerivAt (fun v : ℝ => v * Real.cosh v)
          (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id u).fun_mul (Real.hasDerivAt_cosh u)
      have hd2 := hd1.fun_sub (Real.hasDerivAt_sinh u)
      simpa [h, one_mul, add_sub_cancel_left] using hd2
    have hh_mono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hh_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hh_deriv u).differentiableAt.differentiableWithinAt)
        fun u hu => by
          rw [(hh_deriv u).deriv]
          have hu0 : 0 ≤ u := Set.mem_Ici.mp (interior_subset hu)
          exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0)
    have hsinh_le : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := fun u hu => by
      have h0 : h 0 ≤ h u := hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      dsimp [h] at h0
      rw [zero_mul, Real.sinh_zero, sub_zero] at h0
      linarith
    let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g
        (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := fun u => by
      have hp : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-u) u := by
        have hp2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
          simpa [sq, two_mul] using (hasDerivAt_id u).fun_mul (hasDerivAt_id u)
        simpa [show -(2 * u / 2) = -u by ring] using (hp2.div_const 2).fun_neg
      have he : HasDerivAt (fun v : ℝ => Real.exp (-(v ^ 2 / 2)))
          (Real.exp (-(u ^ 2 / 2)) * (-u)) u := (Real.hasDerivAt_exp _).comp u hp
      have hm := he.fun_mul (Real.hasDerivAt_cosh u)
      have hval : Real.exp (-(u ^ 2 / 2)) * (-u) * Real.cosh u +
          Real.exp (-(u ^ 2 / 2)) * Real.sinh u =
          Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u) := by ring
      simpa [g] using hval ▸ hm
    have hg_anti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
        fun u hu => by
          rw [(hg_deriv u).deriv]
          have hu0 : 0 ≤ u := Set.mem_Ici.mp (interior_subset hu)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hsinh_le u hu0))
    have hg_le1 : g x ≤ 1 := by
      have hg0 : g 0 = 1 := by simp [g]
      rw [← hg0]
      exact hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    dsimp [g] at hg_le1
    rw [Real.exp_neg] at hg_le1
    calc Real.cosh x = Real.exp (x ^ 2 / 2) * ((Real.exp (x ^ 2 / 2))⁻¹ * Real.cosh x) := by
          field_simp [hexp_pos.ne']
      _ ≤ Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hg_le1 hexp_pos.le
      _ = Real.exp (x ^ 2 / 2) := mul_one _
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · rw [← Real.cosh_neg t, ← neg_sq t]
    exact hnonneg (-t) (neg_nonneg.mpr ht)

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    1 - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (1 - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hga0 : 0 ≤ g a := hg0 a (Finset.mem_insert_self a s)
    have hga1 : g a ≤ 1 := hg1 a (Finset.mem_insert_self a s)
    have hgs0 : ∀ i ∈ s, 0 ≤ g i := fun i hi => hg0 i (Finset.mem_insert_of_mem hi)
    have hgs1 : ∀ i ∈ s, g i ≤ 1 := fun i hi => hg1 i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg hgs0
    have hprod1 : ∏ i ∈ s, g i ≤ 1 := Finset.prod_le_one hgs0 hgs1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih hgs0 hgs1
    nlinarith

theorem solution
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {b α ℓ : ℝ} (hb : 0 < b) (hα0 : 0 < α) (_hα1 : α < 1) (hℓ : b ≤ ℓ)
    (h1 : ∀ j : ℕ, 1 ≤ j → μ {ω | b < |M j ω - M (j - 1) ω|} < ENNReal.ofReal α)
    (h2 : ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂μ,
      μ[fun ω' => |M j ω' - M (j - 1) ω'| *
          {ω'' | b < |M j ω'' - M (j - 1) ω''|}.indicator (fun _ => (1 : ℝ)) ω' | ℱ (j - 1)] ω ≤
        ℓ * μ[{ω' | b < |M j ω' - M (j - 1) ω'|}.indicator (fun _ => (1 : ℝ)) | ℱ (j - 1)] ω)
    (N : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 < C) :
    μ {ω | C * b * Real.sqrt N < |M N ω - M 0 ω|} <
      ENNReal.ofReal (2 * Real.exp (-C ^ 2 / 2) + N * α * ℓ / b) := by
  let D : ℕ → Ω → ℝ := fun j ω => M j ω - M (j - 1) ω
  let B : ℕ → Set Ω := fun j => {ω | b < |D j ω|}
  let αf : ℕ → Ω → ℝ := fun j => μ[(B j).indicator (fun _ => (1 : ℝ)) | ℱ (j - 1)]
  let μf : ℕ → Ω → ℝ := fun j => μ[(B j)ᶜ.indicator (D j) | ℱ (j - 1)]
  let q : ℕ → Ω → ℝ := fun j ω =>
    if |μf j ω| ≤ b * αf j ω then 1 else b / (|μf j ω| + (1 - αf j ω) * b)
  let G : ℕ → Ω → ℝ := fun j ω => q j ω * (B j)ᶜ.indicator (fun _ => (1 : ℝ)) ω
  have hD_sm : ∀ j : ℕ, StronglyMeasurable[ℱ j] (D j) := fun j =>
    (hM.1 j).sub ((hM.1 (j - 1)).mono (ℱ.mono (Nat.sub_le j 1)))
  have hD_int : ∀ j : ℕ, Integrable (D j) μ := fun j =>
    (hM.integrable j).sub (hM.integrable (j - 1))
  have hB_ms_sub : ∀ j : ℕ, MeasurableSet[ℱ j] (B j) := fun j =>
    (continuous_abs.comp_stronglyMeasurable (hD_sm j)).measurable measurableSet_Ioi
  have hB_ms : ∀ j : ℕ, MeasurableSet (B j) := fun j => ℱ.le j _ (hB_ms_sub j)
  have hα_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j - 1)] (αf j) := fun _ =>
    stronglyMeasurable_condExp
  have hμ_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j - 1)] (μf j) := fun _ =>
    stronglyMeasurable_condExp
  have hq_sm : ∀ j : ℕ, StronglyMeasurable[ℱ (j - 1)] (q j) := fun j => by
    have hcond_ms : MeasurableSet[ℱ (j - 1)] {ω | |μf j ω| ≤ b * αf j ω} := by
      have hdiff : StronglyMeasurable[ℱ (j - 1)] (fun ω => b * αf j ω - |μf j ω|) :=
        ((hα_sm j).const_mul b).sub (continuous_abs.comp_stronglyMeasurable (hμ_sm j))
      have hpre : {ω | |μf j ω| ≤ b * αf j ω} = (fun ω => b * αf j ω - |μf j ω|) ⁻¹' Set.Ici 0 := by
        ext ω; simp [sub_nonneg]
      rw [hpre]
      exact hdiff.measurable measurableSet_Ici
    exact StronglyMeasurable.ite hcond_ms
      stronglyMeasurable_const
      (stronglyMeasurable_const.div
        ((continuous_abs.comp_stronglyMeasurable (hμ_sm j)).add
          ((stronglyMeasurable_const.sub (hα_sm j)).mul stronglyMeasurable_const)))
  have hG_sm : ∀ j : ℕ, StronglyMeasurable[ℱ j] (G j) := fun j => by
    have hq_j : StronglyMeasurable[ℱ j] (q j) := (hq_sm j).mono (ℱ.mono (Nat.sub_le j 1))
    have hind_j : StronglyMeasurable[ℱ j] ((B j)ᶜ.indicator (fun _ => (1 : ℝ))) :=
      stronglyMeasurable_const.indicator (hB_ms_sub j).compl
    exact hq_j.mul hind_j
  have hq_bounds : ∀ j : ℕ, ∀ ω : Ω, 0 ≤ q j ω ∧ q j ω ≤ 1 := fun j ω => by
    dsimp [q]
    split_ifs with hcond
    · exact ⟨zero_le_one, le_rfl⟩
    · have hgt : b * αf j ω < |μf j ω| := lt_of_not_ge hcond
      have hden_gt : b < |μf j ω| + (1 - αf j ω) * b := by linarith
      have hden_pos : 0 < |μf j ω| + (1 - αf j ω) * b := hb.trans hden_gt
      exact ⟨div_nonneg hb.le hden_pos.le, (div_le_one hden_pos).mpr hden_gt.le⟩
  have hG_bounds : ∀ j : ℕ, ∀ ω : Ω, 0 ≤ G j ω ∧ G j ω ≤ 1 := fun j ω => by
    dsimp [G]
    obtain ⟨hq0, hq1⟩ := hq_bounds j ω
    by_cases hω : ω ∈ (B j)ᶜ <;> simp [hω, hq0, hq1]
  have hα_bounds : ∀ j : ℕ, ∀ᵐ ω ∂μ, 0 ≤ αf j ω ∧ αf j ω ≤ 1 := fun j => by
    have h0 : 0 ≤ᵐ[μ] αf j := condExp_nonneg (ae_of_all μ fun ω =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    have h1_le : αf j ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | ℱ (j - 1)] := by
      refine condExp_mono ?_ (integrable_const 1) (ae_of_all μ fun ω => ?_)
      · exact (integrable_const (1 : ℝ)).indicator (hB_ms j)
      · by_cases hω : ω ∈ B j <;> simp [hω]
    have h1_eq : μ[fun _ : Ω => (1 : ℝ) | ℱ (j - 1)] = fun _ => (1 : ℝ) :=
      condExp_const (ℱ.le (j - 1)) (1 : ℝ)
    filter_upwards [h0, h1_le] with ω hω0 hω1
    rw [h1_eq] at hω1
    exact ⟨hω0, hω1⟩
  have hμ_bound : ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂μ, |μf j ω| ≤ ℓ * αf j ω := by
    intro j hj
    have hD_ce : μ[D j | ℱ (j - 1)] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hM.integrable j) (hM.integrable (j - 1)) (ℱ (j - 1))
      have hmart : μ[M j | ℱ (j - 1)] =ᵐ[μ] M (j - 1) := hM.condExp_ae_eq (Nat.sub_le j 1)
      have hself : μ[M (j - 1) | ℱ (j - 1)] = M (j - 1) :=
        condExp_of_stronglyMeasurable (ℱ.le (j - 1)) (hM.1 (j - 1)) (hM.integrable (j - 1))
      filter_upwards [hsub, hmart] with ω h1w h2w
      change μ[M j - M (j - 1) | ℱ (j - 1)] ω = 0
      rw [h1w]
      simp [h2w, hself]
    have hsplit_int1 : Integrable ((B j)ᶜ.indicator (D j)) μ :=
      (hD_int j).indicator (hB_ms j).compl
    have hsplit_int2 : Integrable ((B j).indicator (D j)) μ :=
      (hD_int j).indicator (hB_ms j)
    have hsum_fn : (B j)ᶜ.indicator (D j) + (B j).indicator (D j) = D j :=
      Set.indicator_compl_add_self (B j) (D j)
    have hadd_ce := condExp_add hsplit_int1 hsplit_int2 (ℱ (j - 1))
    have hμ_neg : μf j =ᵐ[μ] -μ[(B j).indicator (D j) | ℱ (j - 1)] := by
      filter_upwards [hadd_ce, hD_ce] with ω hadd h0
      have h0' : (μ[(B j)ᶜ.indicator (D j) + (B j).indicator (D j) | ℱ (j - 1)]) ω = 0 := by
        rwa [hsum_fn]
      have hsum0 : μf j ω + (μ[(B j).indicator (D j) | ℱ (j - 1)]) ω = 0 := by
        simpa [μf] using hadd.symm.trans h0'
      exact eq_neg_of_add_eq_zero_left hsum0
    have habs_ce : |μ[(B j).indicator (D j) | ℱ (j - 1)]| ≤ᵐ[μ]
        μ[fun ω' => |(B j).indicator (D j) ω'| | ℱ (j - 1)] :=
      abs_condExp_ae_le_condExp_abs _
    have hfun_eq : (fun ω' => |(B j).indicator (D j) ω'|) =
        (fun ω' => |D j ω'| * (B j).indicator (fun _ => (1 : ℝ)) ω') := by
      ext ω'
      by_cases hω' : ω' ∈ B j <;> simp [hω']
    have h2j := h2 j hj
    filter_upwards [hμ_neg, habs_ce, h2j] with ω hneg habs hℓα
    rw [hneg, Pi.neg_apply, abs_neg]
    refine habs.trans ?_
    simpa [hfun_eq, αf, D, B] using hℓα
  have h1_sub_q_le : ∀ j : ℕ, 1 ≤ j →
      ∀ᵐ ω ∂μ, 1 - q j ω * (1 - αf j ω) ≤ (ℓ / b) * αf j ω := by
    intro j hj
    filter_upwards [hα_bounds j, hμ_bound j hj] with ω ⟨hα0w, _hα1w⟩ hμw
    dsimp [q]
    split_ifs with hcond
    · have h1le : 1 ≤ ℓ / b := (one_le_div hb).mpr hℓ
      nlinarith
    · have hgt : b * αf j ω < |μf j ω| := lt_of_not_ge hcond
      have hden_gt : b < |μf j ω| + (1 - αf j ω) * b := by linarith
      have hden_pos : 0 < |μf j ω| + (1 - αf j ω) * b := hb.trans hden_gt
      have hrem : 1 - b / (|μf j ω| + (1 - αf j ω) * b) * (1 - αf j ω) =
          |μf j ω| / (|μf j ω| + (1 - αf j ω) * b) := by
        have hd : |μf j ω| + b * (1 - αf j ω) ≠ 0 := by linarith
        rw [div_mul_eq_mul_div, show |μf j ω| + (1 - αf j ω) * b = |μf j ω| + b * (1 - αf j ω) by ring]
        field_simp [hd]
        ring
      rw [hrem]
      calc |μf j ω| / (|μf j ω| + (1 - αf j ω) * b)
          ≤ |μf j ω| / b := div_le_div_of_nonneg_left (abs_nonneg _) hb hden_gt.le
        _ ≤ (ℓ * αf j ω) / b := div_le_div_of_nonneg_right hμw hb.le
        _ = (ℓ / b) * αf j ω := by ring
  have hone_step_ce : ∀ (j : ℕ) (_hj : 1 ≤ j) (lam : ℝ),
      ∀ᵐ ω ∂μ, μ[fun ω' => G j ω' * Real.exp (lam * D j ω') | ℱ (j - 1)] ω ≤
        Real.exp (lam ^ 2 * b ^ 2 / 2) := by
    intro j hj lam
    let f_ind : Ω → ℝ := fun ω => (B j)ᶜ.indicator (fun _ => (1 : ℝ)) ω * Real.exp (lam * D j ω)
    have hf_sm : StronglyMeasurable f_ind :=
      (stronglyMeasurable_const.indicator (hB_ms j).compl).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
          ((hD_sm j).mono (ℱ.le j)))
    have hf_bdd : ∀ ω : Ω, ‖f_ind ω‖ ≤ Real.exp (|lam| * b) := fun ω => by
      dsimp [f_ind]
      by_cases hω : ω ∈ B j
      · simp [hω, (Real.exp_pos _).le]
      · have hDb : |D j ω| ≤ b := le_of_not_gt hω
        have hlam_D : lam * D j ω ≤ |lam| * b := by
          calc lam * D j ω ≤ |lam * D j ω| := le_abs_self _
            _ = |lam| * |D j ω| := abs_mul _ _
            _ ≤ |lam| * b := mul_le_mul_of_nonneg_left hDb (abs_nonneg _)
        have hsimp : (B j)ᶜ.indicator (fun _ => (1 : ℝ)) ω = 1 :=
          Set.indicator_of_mem hω _
        rw [hsimp, one_mul]
        simp only [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hlam_D
    have hf_int : Integrable f_ind μ :=
      Integrable.of_bound hf_sm.aestronglyMeasurable (Real.exp (|lam| * b)) (ae_of_all μ hf_bdd)
    have hGf_eq : (fun ω' => G j ω' * Real.exp (lam * D j ω')) = q j * f_ind := by
      ext ω'; simp [G, f_ind, mul_assoc]
    have hGf_int : Integrable (q j * f_ind) μ := by
      refine Integrable.of_bound
        (((hq_sm j).mono (ℱ.le (j - 1))).aestronglyMeasurable.mul hf_sm.aestronglyMeasurable)
        (Real.exp (|lam| * b)) (ae_of_all μ fun ω => ?_)
      obtain ⟨hq0, hq1⟩ := hq_bounds j ω
      calc ‖(q j * f_ind) ω‖ = |q j ω| * ‖f_ind ω‖ := by simp [Real.norm_eq_abs]
        _ ≤ 1 * Real.exp (|lam| * b) :=
            mul_le_mul (by rwa [abs_of_nonneg hq0]) (hf_bdd ω) (norm_nonneg _) zero_le_one
        _ = Real.exp (|lam| * b) := one_mul _
    have hpull : μ[fun ω' => G j ω' * Real.exp (lam * D j ω') | ℱ (j - 1)] =ᵐ[μ]
        q j * μ[f_ind | ℱ (j - 1)] := by
      rw [hGf_eq]
      exact condExp_mul_of_stronglyMeasurable_left (hq_sm j) hGf_int hf_int
    let rhs_pt : Ω → ℝ := fun ω =>
      Real.cosh (lam * b) * (1 - (B j).indicator (fun _ => (1 : ℝ)) ω) +
        (Real.sinh (lam * b) / b) * (B j)ᶜ.indicator (D j) ω
    have hrhs_pt_int : Integrable rhs_pt μ :=
      ((integrable_const (1 : ℝ)).sub ((integrable_const (1 : ℝ)).indicator (hB_ms j))).const_mul _
        |>.add (((hD_int j).indicator (hB_ms j).compl).const_mul _)
    have hpt_le : f_ind ≤ᵐ[μ] rhs_pt := ae_of_all μ fun ω => by
      dsimp [f_ind, rhs_pt]
      by_cases hω : ω ∈ B j
      · simp [hω]
      · have hDb : |D j ω| ≤ b := le_of_not_gt hω
        have hcomp : (B j)ᶜ.indicator (fun _ => (1 : ℝ)) ω = 1 := Set.indicator_of_mem hω _
        have hcomp_D : (B j)ᶜ.indicator (D j) ω = D j ω := Set.indicator_of_mem hω _
        have hnotB : (B j).indicator (fun _ => (1 : ℝ)) ω = 0 := Set.indicator_of_notMem hω _
        rw [hcomp, one_mul, hnotB, sub_zero, mul_one, hcomp_D]
        exact exp_le_cosh_add_sinh hb hDb
    have hce_le : μ[f_ind | ℱ (j - 1)] ≤ᵐ[μ] μ[rhs_pt | ℱ (j - 1)] :=
      condExp_mono hf_int hrhs_pt_int hpt_le
    have hrhs_ce : μ[rhs_pt | ℱ (j - 1)] =ᵐ[μ] fun ω =>
        Real.cosh (lam * b) * (1 - αf j ω) + (Real.sinh (lam * b) / b) * μf j ω := by
      have ha_int : Integrable (fun ω => Real.cosh (lam * b) *
          (1 - (B j).indicator (fun _ => (1 : ℝ)) ω)) μ :=
        ((integrable_const (1 : ℝ)).sub ((integrable_const (1 : ℝ)).indicator (hB_ms j))).const_mul _
      have hb_int : Integrable (fun ω => (Real.sinh (lam * b) / b) *
          (B j)ᶜ.indicator (D j) ω) μ :=
        ((hD_int j).indicator (hB_ms j).compl).const_mul _
      have hadd := condExp_add ha_int hb_int (ℱ (j - 1))
      have hsm1 : μ[fun ω => Real.cosh (lam * b) *
          (1 - (B j).indicator (fun _ => (1 : ℝ)) ω) | ℱ (j - 1)] =ᵐ[μ]
          fun ω => Real.cosh (lam * b) * (1 - αf j ω) := by
        have hsmul := condExp_smul (μ := μ) (Real.cosh (lam * b))
          (fun ω => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω) (ℱ (j - 1))
        have hsub1 := condExp_sub (integrable_const (μ := μ) (1 : ℝ))
          ((integrable_const (μ := μ) (1 : ℝ)).indicator (hB_ms j)) (ℱ (j - 1))
        have hc1 : μ[fun _ : Ω => (1 : ℝ) | ℱ (j - 1)] = fun _ => (1 : ℝ) :=
          condExp_const (ℱ.le (j - 1)) (1 : ℝ)
        filter_upwards [hsub1, hsmul] with ω hω hsm
        have h1 : (μ[fun ω' => Real.cosh (lam * b) *
            (1 - (B j).indicator (fun _ => (1 : ℝ)) ω') | ℱ (j - 1)]) ω =
            Real.cosh (lam * b) *
              (μ[fun ω' => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω' | ℱ (j - 1)]) ω := hsm
        rw [h1]
        have hω' : (μ[fun ω' => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω' | ℱ (j - 1)]) ω =
            (μ[fun _ : Ω => (1 : ℝ) | ℱ (j - 1)] - αf j) ω := hω
        rw [hω', Pi.sub_apply, hc1]
      have hsm2 : μ[fun ω => (Real.sinh (lam * b) / b) *
          (B j)ᶜ.indicator (D j) ω | ℱ (j - 1)] =ᵐ[μ]
          fun ω => (Real.sinh (lam * b) / b) * μf j ω := by
        have hsmul := condExp_smul (μ := μ) (Real.sinh (lam * b) / b)
          ((B j)ᶜ.indicator (D j)) (ℱ (j - 1))
        filter_upwards [hsmul] with ω hsm
        exact hsm
      filter_upwards [hadd, hsm1, hsm2] with ω haddw h1w h2w
      change μ[(fun ω' => Real.cosh (lam * b) * (1 - (B j).indicator (fun _ => (1 : ℝ)) ω')) +
          (fun ω' => (Real.sinh (lam * b) / b) * (B j)ᶜ.indicator (D j) ω') | ℱ (j - 1)] ω = _
      rw [haddw, Pi.add_apply, h1w, h2w]
    filter_upwards [hpull, hce_le, hrhs_ce, hα_bounds j] with ω hpullw hcew hrhs_w ⟨hα0w, hα1w⟩
    rw [hpullw, Pi.mul_apply]
    obtain ⟨hq0w, hq1w⟩ := hq_bounds j ω
    have hf_ub : μ[f_ind | ℱ (j - 1)] ω ≤
        Real.cosh (lam * b) * (1 - αf j ω) + (Real.sinh (lam * b) / b) * μf j ω :=
      hcew.trans hrhs_w.le
    have hq_ub : q j ω * μ[f_ind | ℱ (j - 1)] ω ≤
        q j ω * (1 - αf j ω) * Real.cosh (lam * b) +
          (Real.sinh (lam * b) / b) * (q j ω * μf j ω) := by
      have hmul := mul_le_mul_of_nonneg_left hf_ub hq0w
      linarith
    let x0 : ℝ :=
      if |μf j ω| ≤ b * αf j ω then (if αf j ω = 0 then 0 else -μf j ω / αf j ω)
      else (if 0 ≤ μf j ω then -b else b)
    have hx0_abs : |x0| ≤ b := by
      dsimp [x0]
      split_ifs with h1c h2c h3c
      · simp [hb.le]
      · have hα_pos : 0 < αf j ω := lt_of_le_of_ne hα0w (Ne.symm h2c)
        rw [abs_div, abs_neg, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
        exact h1c
      · rw [abs_neg, abs_of_pos hb]
      · rw [abs_of_pos hb]
    have hcancel : q j ω * μf j ω + (1 - q j ω * (1 - αf j ω)) * x0 = 0 := by
      dsimp [q, x0]
      by_cases h1c : |μf j ω| ≤ b * αf j ω
      · rw [if_pos h1c, if_pos h1c]
        by_cases h2c : αf j ω = 0
        · rw [if_pos h2c]
          have hμ0 : μf j ω = 0 := by
            rw [h2c, mul_zero] at h1c
            exact abs_nonpos_iff.mp h1c
          rw [hμ0]; ring
        · rw [if_neg h2c]
          have h1m : 1 - 1 * (1 - αf j ω) = αf j ω := by ring
          rw [one_mul, h1m]
          field_simp [h2c]; ring
      · rw [if_neg h1c, if_neg h1c]
        have hgt : b * αf j ω < |μf j ω| := lt_of_not_ge h1c
        have hden_pos : 0 < |μf j ω| + (1 - αf j ω) * b := by linarith
        by_cases h3c : 0 ≤ μf j ω
        · rw [if_pos h3c]
          have habs : |μf j ω| = μf j ω := abs_of_nonneg h3c
          rw [habs] at hden_pos ⊢
          set d := μf j ω + (1 - αf j ω) * b
          have hd : d ≠ 0 := hden_pos.ne'
          have hdiv : d * (b / d) = b := mul_div_cancel₀ b hd
          have hprod : d * (b / d * μf j ω + (1 - b / d * (1 - αf j ω)) * (-b)) = 0 := by
            calc d * (b / d * μf j ω + (1 - b / d * (1 - αf j ω)) * (-b))
                = (d * (b / d)) * μf j ω + (d - (d * (b / d)) * (1 - αf j ω)) * (-b) := by ring
              _ = b * μf j ω + (d - b * (1 - αf j ω)) * (-b) := by rw [hdiv]
              _ = 0 := by dsimp [d]; ring
          exact (mul_eq_zero.mp hprod).resolve_left hd
        · rw [if_neg h3c]
          have hneg : μf j ω < 0 := lt_of_not_ge h3c
          have habs : |μf j ω| = -μf j ω := abs_of_neg hneg
          rw [habs] at hden_pos ⊢
          set d := -μf j ω + (1 - αf j ω) * b
          have hd : d ≠ 0 := hden_pos.ne'
          have hdiv : d * (b / d) = b := mul_div_cancel₀ b hd
          have hprod : d * (b / d * μf j ω + (1 - b / d * (1 - αf j ω)) * b) = 0 := by
            calc d * (b / d * μf j ω + (1 - b / d * (1 - αf j ω)) * b)
                = (d * (b / d)) * μf j ω + (d - (d * (b / d)) * (1 - αf j ω)) * b := by ring
              _ = b * μf j ω + (d - b * (1 - αf j ω)) * b := by rw [hdiv]
              _ = 0 := by dsimp [d]; ring
          exact (mul_eq_zero.mp hprod).resolve_left hd
    have hw_nonneg : 0 ≤ 1 - q j ω * (1 - αf j ω) := by
      have h1α0 : 0 ≤ 1 - αf j ω := sub_nonneg.mpr hα1w
      have h1α1 : 1 - αf j ω ≤ 1 := by linarith
      nlinarith
    have hexp_x0 := exp_le_cosh_add_sinh hb hx0_abs (lam := lam)
    have h0_le : 0 ≤ (1 - q j ω * (1 - αf j ω)) * Real.exp (lam * x0) :=
      mul_nonneg hw_nonneg (Real.exp_pos _).le
    have h2_le : (1 - q j ω * (1 - αf j ω)) * Real.exp (lam * x0) ≤
        (1 - q j ω * (1 - αf j ω)) * (Real.cosh (lam * b) + (Real.sinh (lam * b) / b) * x0) :=
      mul_le_mul_of_nonneg_left hexp_x0 hw_nonneg
    have hsum_cosh : q j ω * μ[f_ind | ℱ (j - 1)] ω ≤ Real.cosh (lam * b) := by
      have htot := add_le_add hq_ub h2_le
      have hid : q j ω * (1 - αf j ω) * Real.cosh (lam * b) +
            (Real.sinh (lam * b) / b) * (q j ω * μf j ω) +
            (1 - q j ω * (1 - αf j ω)) * (Real.cosh (lam * b) + (Real.sinh (lam * b) / b) * x0) =
          Real.cosh (lam * b) +
            (Real.sinh (lam * b) / b) * (q j ω * μf j ω + (1 - q j ω * (1 - αf j ω)) * x0) := by
        ring
      rw [hid, hcancel, mul_zero, add_zero] at htot
      linarith
    refine hsum_cosh.trans ?_
    have hcosh := cosh_le_exp_sq_div_two (lam * b)
    rwa [show (lam * b) ^ 2 / 2 = lam ^ 2 * b ^ 2 / 2 by ring] at hcosh
  -- Bounded exponential supermartingale induction
  let prodG : ℕ → Ω → ℝ := fun k ω => ∏ j ∈ Finset.Icc 1 k, G j ω
  let P : ℕ → ℝ → Ω → ℝ := fun k lam ω => prodG k ω * Real.exp (lam * (M k ω - M 0 ω))
  have hprodG_sm : ∀ k : ℕ, StronglyMeasurable[ℱ k] (prodG k) := fun k => by
    refine Finset.stronglyMeasurable_fun_prod _ fun j hj => ?_
    exact (hG_sm j).mono (ℱ.mono (Finset.mem_Icc.mp hj).2)
  have hprodG_bounds : ∀ k : ℕ, ∀ ω : Ω, 0 ≤ prodG k ω ∧ prodG k ω ≤ 1 := fun k ω =>
    ⟨Finset.prod_nonneg fun j _ => (hG_bounds j ω).1,
     Finset.prod_le_one (fun j _ => (hG_bounds j ω).1) (fun j _ => (hG_bounds j ω).2)⟩
  have hP_sm : ∀ k : ℕ, ∀ lam : ℝ, StronglyMeasurable[ℱ k] (P k lam) := fun k lam => by
    have hdiff_sm : StronglyMeasurable[ℱ k] (fun ω => M k ω - M 0 ω) :=
      (hM.1 k).sub ((hM.1 0).mono (ℱ.mono (Nat.zero_le k)))
    have hexp_sm : StronglyMeasurable[ℱ k] (fun ω => Real.exp (lam * (M k ω - M 0 ω))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable hdiff_sm
    exact (hprodG_sm k).mul hexp_sm
  have hP_bounds : ∀ (k : ℕ) (lam : ℝ) (ω : Ω),
      0 ≤ P k lam ω ∧ P k lam ω ≤ Real.exp ((k : ℝ) * (|lam| * b)) := by
    intro k lam
    induction k with
    | zero =>
      intro ω
      simp [P, prodG]
    | succ k ih =>
      intro ω
      have hP0 : 0 ≤ P (k + 1) lam ω :=
        mul_nonneg (hprodG_bounds (k + 1) ω).1 (Real.exp_pos _).le
      refine ⟨hP0, ?_⟩
      have hsplit_G : prodG (k + 1) ω = prodG k ω * G (k + 1) ω := by
        dsimp [prodG]
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos k)]
      have hsplit_M : M (k + 1) ω - M 0 ω = (M k ω - M 0 ω) + D (k + 1) ω := by
        change M (k + 1) ω - M 0 ω = (M k ω - M 0 ω) + (M (k + 1) ω - M k ω)
        ring
      have hsplit_P : P (k + 1) lam ω =
          P k lam ω * (G (k + 1) ω * Real.exp (lam * D (k + 1) ω)) := by
        dsimp [P]
        rw [hsplit_G, hsplit_M, mul_add, Real.exp_add]
        ring
      rw [hsplit_P]
      by_cases hω : ω ∈ B (k + 1)
      · have hG0 : G (k + 1) ω = 0 := by
          dsimp [G]
          rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), mul_zero]
        rw [hG0, zero_mul, mul_zero]
        exact (Real.exp_pos _).le
      · have hDb : |D (k + 1) ω| ≤ b := le_of_not_gt hω
        have hstep_le : G (k + 1) ω * Real.exp (lam * D (k + 1) ω) ≤ Real.exp (|lam| * b) := by
          have hlam_D : lam * D (k + 1) ω ≤ |lam| * b := by
            calc lam * D (k + 1) ω ≤ |lam * D (k + 1) ω| := le_abs_self _
              _ = |lam| * |D (k + 1) ω| := abs_mul _ _
              _ ≤ |lam| * b := mul_le_mul_of_nonneg_left hDb (abs_nonneg lam)
          calc G (k + 1) ω * Real.exp (lam * D (k + 1) ω)
              ≤ 1 * Real.exp (|lam| * b) :=
                mul_le_mul (hG_bounds (k + 1) ω).2 (Real.exp_le_exp.mpr hlam_D)
                  (Real.exp_pos _).le zero_le_one
            _ = Real.exp (|lam| * b) := one_mul _
        calc P k lam ω * (G (k + 1) ω * Real.exp (lam * D (k + 1) ω))
            ≤ Real.exp ((k : ℝ) * (|lam| * b)) * Real.exp (|lam| * b) :=
              mul_le_mul (ih ω).2 hstep_le
                (mul_nonneg (hG_bounds (k + 1) ω).1 (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * (|lam| * b)) := by
              rw [← Real.exp_add]; push_cast; congr 1; ring
  have hP_int : ∀ (k : ℕ) (lam : ℝ), Integrable (P k lam) μ := fun k lam => by
    refine Integrable.of_bound ((hP_sm k lam).mono (ℱ.le k)).aestronglyMeasurable
      (Real.exp ((k : ℝ) * (|lam| * b))) (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hP_bounds k lam ω).1]
    exact (hP_bounds k lam ω).2
  have hP_expect_le : ∀ (k : ℕ) (lam : ℝ),
      ∫ ω, P k lam ω ∂μ ≤ Real.exp ((k : ℝ) * (lam ^ 2 * b ^ 2 / 2)) := by
    intro k lam
    induction k with
    | zero =>
      have hP0_eq : (fun ω => P 0 lam ω) = fun _ => (1 : ℝ) := by
        ext ω; simp [P, prodG]
      rw [hP0_eq, integral_const]
      simp
    | succ k ih =>
      let f_step : Ω → ℝ := fun ω => G (k + 1) ω * Real.exp (lam * D (k + 1) ω)
      have hf_sm : StronglyMeasurable f_step :=
        ((hG_sm (k + 1)).mono (ℱ.le (k + 1))).mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
            ((hD_sm (k + 1)).mono (ℱ.le (k + 1))))
      have hf_bdd : ∀ ω : Ω, ‖f_step ω‖ ≤ Real.exp (|lam| * b) := fun ω => by
        dsimp [f_step]
        by_cases hω : ω ∈ B (k + 1)
        · have hG0 : G (k + 1) ω = 0 := by
            dsimp [G]
            rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), mul_zero]
          simp [hG0, (Real.exp_pos _).le]
        · have hDb : |D (k + 1) ω| ≤ b := le_of_not_gt hω
          have hlam_D : lam * D (k + 1) ω ≤ |lam| * b := by
            calc lam * D (k + 1) ω ≤ |lam * D (k + 1) ω| := le_abs_self _
              _ = |lam| * |D (k + 1) ω| := abs_mul _ _
              _ ≤ |lam| * b := mul_le_mul_of_nonneg_left hDb (abs_nonneg lam)
          simp only [abs_of_nonneg (mul_nonneg (hG_bounds (k + 1) ω).1 (Real.exp_pos _).le)]
          calc G (k + 1) ω * Real.exp (lam * D (k + 1) ω)
              ≤ 1 * Real.exp (|lam| * b) :=
                mul_le_mul (hG_bounds (k + 1) ω).2 (Real.exp_le_exp.mpr hlam_D)
                  (Real.exp_pos _).le zero_le_one
            _ = Real.exp (|lam| * b) := one_mul _
      have hf_int : Integrable f_step μ :=
        Integrable.of_bound hf_sm.aestronglyMeasurable (Real.exp (|lam| * b)) (ae_of_all μ hf_bdd)
      have hP_split : P (k + 1) lam = P k lam * f_step := by
        ext ω
        dsimp [P, f_step]
        have hsplit_G : prodG (k + 1) ω = prodG k ω * G (k + 1) ω := by
          dsimp [prodG]
          rw [Finset.prod_Icc_succ_top (Nat.succ_pos k)]
        have hsplit_M : M (k + 1) ω - M 0 ω = (M k ω - M 0 ω) + D (k + 1) ω := by
          change M (k + 1) ω - M 0 ω = (M k ω - M 0 ω) + (M (k + 1) ω - M k ω)
          ring
        rw [hsplit_G, hsplit_M, mul_add, Real.exp_add]
        ring
      have hpull : μ[P k lam * f_step | ℱ k] =ᵐ[μ] P k lam * μ[f_step | ℱ k] :=
        condExp_mul_of_stronglyMeasurable_left (hP_sm k lam)
          (hP_split ▸ hP_int (k + 1) lam) hf_int
      have hce_step : ∀ᵐ ω ∂μ, μ[f_step | ℱ k] ω ≤ Real.exp (lam ^ 2 * b ^ 2 / 2) := by
        simpa [f_step] using hone_step_ce (k + 1) (Nat.succ_pos k) lam
      have hint_rhs : Integrable (fun ω => Real.exp (lam ^ 2 * b ^ 2 / 2) * P k lam ω) μ :=
        (hP_int k lam).const_mul _
      calc ∫ ω, P (k + 1) lam ω ∂μ
          = ∫ ω, (P k lam * f_step) ω ∂μ := by rw [hP_split]
        _ = ∫ ω, μ[P k lam * f_step | ℱ k] ω ∂μ := (integral_condExp (ℱ.le k)).symm
        _ = ∫ ω, (P k lam * μ[f_step | ℱ k]) ω ∂μ := integral_congr_ae hpull
        _ ≤ ∫ ω, Real.exp (lam ^ 2 * b ^ 2 / 2) * P k lam ω ∂μ := by
            refine integral_mono_ae ?_ hint_rhs ?_
            · exact integrable_condExp.congr hpull
            · filter_upwards [hce_step] with ω hω
              rw [Pi.mul_apply]
              exact (mul_le_mul_of_nonneg_left hω (hP_bounds k lam ω).1).trans_eq (mul_comm _ _)
        _ = Real.exp (lam ^ 2 * b ^ 2 / 2) * ∫ ω, P k lam ω ∂μ := integral_const_mul _ _
        _ ≤ Real.exp (lam ^ 2 * b ^ 2 / 2) * Real.exp ((k : ℝ) * (lam ^ 2 * b ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (lam ^ 2 * b ^ 2 / 2)) := by
            rw [← Real.exp_add]; push_cast; congr 1; ring
  -- Bound on 1 - prodG N
  have h1_sub_G_int : ∀ j : ℕ, Integrable (fun ω => 1 - G j ω) μ := fun j =>
    Integrable.of_bound ((stronglyMeasurable_const.sub ((hG_sm j).mono (ℱ.le j))).aestronglyMeasurable)
      1 (ae_of_all μ fun ω => by
        obtain ⟨h0, h1g⟩ := hG_bounds j ω
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith)
  have h1_sub_q_int : ∀ j : ℕ, Integrable (fun ω => 1 - q j ω * (1 - αf j ω)) μ := fun j => by
    refine Integrable.of_mem_Icc (a := (-1 : ℝ)) (b := 2) ?_ ?_
    · exact (measurable_const.sub (((hq_sm j).mono (ℱ.le (j - 1))).measurable.mul
        (measurable_const.sub ((hα_sm j).mono (ℱ.le (j - 1))).measurable))).aemeasurable
    · filter_upwards [hα_bounds j] with ω ⟨hα0w, hα1w⟩
      obtain ⟨hq0w, hq1w⟩ := hq_bounds j ω
      have h1α0 : 0 ≤ 1 - αf j ω := sub_nonneg.mpr hα1w
      have h1α1 : 1 - αf j ω ≤ 1 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
  have hone_sub_G_expect : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, (1 - G j ω) ∂μ < (ℓ / b) * α := by
    intro j hj
    have hcomp_eq : (B j)ᶜ.indicator (fun _ => (1 : ℝ)) =
        fun ω => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω := by
      ext ω
      by_cases hω : ω ∈ B j <;> simp [hω]
    have h1G_eq : (fun ω => 1 - G j ω) =
        fun ω => 1 - q j ω * (1 - (B j).indicator (fun _ => (1 : ℝ)) ω) := by
      ext ω; simp [G, hcomp_eq]
    have hce_1G : μ[fun ω => 1 - G j ω | ℱ (j - 1)] =ᵐ[μ]
        fun ω => 1 - q j ω * (1 - αf j ω) := by
      have hind_int : Integrable ((B j).indicator (fun _ => (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator (hB_ms j)
      have h1_ind_int : Integrable (fun ω => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω) μ :=
        (integrable_const (1 : ℝ)).sub hind_int
      have hq_ind_int : Integrable (q j * fun ω => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω) μ := by
        refine Integrable.of_bound
          (((hq_sm j).mono (ℱ.le (j - 1))).aestronglyMeasurable.mul
            h1_ind_int.aestronglyMeasurable) 1 (ae_of_all μ fun ω => by
          obtain ⟨hq0w, hq1w⟩ := hq_bounds j ω
          have h01 : 0 ≤ 1 - (B j).indicator (fun _ => (1 : ℝ)) ω ∧
              1 - (B j).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := by
            by_cases hω : ω ∈ B j <;> simp [hω]
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq0w h01.1)]
          nlinarith)
      have hsub := condExp_sub (integrable_const (1 : ℝ)) hq_ind_int (ℱ (j - 1))
      have hc1 : μ[fun _ : Ω => (1 : ℝ) | ℱ (j - 1)] = fun _ => (1 : ℝ) :=
        condExp_const (ℱ.le (j - 1)) (1 : ℝ)
      have hpull := condExp_mul_of_stronglyMeasurable_left (hq_sm j) hq_ind_int h1_ind_int
      have hsub_ind := condExp_sub (integrable_const (1 : ℝ)) hind_int (ℱ (j - 1))
      filter_upwards [hsub, hpull, hsub_ind] with ω hsubw hpullw hsubindw
      rw [h1G_eq]
      have hsub' : (μ[fun ω' => 1 - q j ω' * (1 - (B j).indicator (fun _ => (1 : ℝ)) ω') |
          ℱ (j - 1)]) ω =
          (μ[fun _ : Ω => (1 : ℝ) | ℱ (j - 1)]) ω -
            (μ[q j * fun ω' => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω' | ℱ (j - 1)]) ω := hsubw
      rw [hsub', hc1, hpullw, Pi.mul_apply]
      have hsubind' : (μ[fun ω' => 1 - (B j).indicator (fun _ => (1 : ℝ)) ω' | ℱ (j - 1)]) ω =
          1 - αf j ω := by
        have hsubind'' : (μ[(fun _ : Ω => (1 : ℝ)) - (B j).indicator (fun _ => (1 : ℝ)) |
            ℱ (j - 1)]) ω =
            (μ[fun _ : Ω => (1 : ℝ) | ℱ (j - 1)] - μ[(B j).indicator (fun _ => (1 : ℝ)) |
              ℱ (j - 1)]) ω := hsubindw
        change (μ[(fun _ : Ω => (1 : ℝ)) - (B j).indicator (fun _ => (1 : ℝ)) | ℱ (j - 1)]) ω = _
        rw [hsubind'']
        simp [hc1, αf]
      rw [hsubind']
    have hα_int : Integrable (αf j) μ := integrable_condExp
    have hstep1 : ∫ ω, (1 - G j ω) ∂μ = ∫ ω, (1 - q j ω * (1 - αf j ω)) ∂μ := by
      rw [← integral_condExp (ℱ.le (j - 1))]
      exact integral_congr_ae hce_1G
    have hstep2 : ∫ ω, (1 - q j ω * (1 - αf j ω)) ∂μ ≤ (ℓ / b) * ∫ ω, αf j ω ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono_ae (h1_sub_q_int j) (hα_int.const_mul _) (h1_sub_q_le j hj)
    have hstep3 : ∫ ω, αf j ω ∂μ = μ.real (B j) := by
      dsimp [αf]
      rw [integral_condExp (ℱ.le (j - 1))]
      change ∫ ω, (B j).indicator 1 ω ∂μ = μ.real (B j)
      exact integral_indicator_one (hB_ms j)
    have hμB_lt : μ.real (B j) < α := by
      have hlt := h1 j hj
      have hne_top : μ (B j) ≠ ⊤ := measure_ne_top μ (B j)
      have hreal : μ.real (B j) < (ENNReal.ofReal α).toReal :=
        ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      simpa [ENNReal.toReal_ofReal hα0.le] using hreal
    have hℓb_pos : 0 < ℓ / b := div_pos (hb.trans_le hℓ) hb
    calc ∫ ω, (1 - G j ω) ∂μ
        = ∫ ω, (1 - q j ω * (1 - αf j ω)) ∂μ := hstep1
      _ ≤ (ℓ / b) * ∫ ω, αf j ω ∂μ := hstep2
      _ = (ℓ / b) * μ.real (B j) := by rw [hstep3]
      _ < (ℓ / b) * α := mul_lt_mul_of_pos_left hμB_lt hℓb_pos
  have h1_sub_prodG_int : Integrable (fun ω => 1 - prodG N ω) μ :=
    Integrable.of_bound ((stronglyMeasurable_const.sub ((hprodG_sm N).mono (ℱ.le N))).aestronglyMeasurable)
      1 (ae_of_all μ fun ω => by
        obtain ⟨h0, h1p⟩ := hprodG_bounds N ω
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith)
  have hone_sub_prodG_lt : ∫ ω, (1 - prodG N ω) ∂μ < (N : ℝ) * α * ℓ / b := by
    have hpt : ∀ ω : Ω, 1 - prodG N ω ≤ ∑ j ∈ Finset.Icc 1 N, (1 - G j ω) := fun ω =>
      one_sub_prod_le_sum (Finset.Icc 1 N) (fun j => G j ω)
        (fun j _ => (hG_bounds j ω).1) (fun j _ => (hG_bounds j ω).2)
    have hsum_int : Integrable (fun ω => ∑ j ∈ Finset.Icc 1 N, (1 - G j ω)) μ :=
      integrable_finsetSum _ fun j _ => h1_sub_G_int j
    have hle1 : ∫ ω, (1 - prodG N ω) ∂μ ≤ ∑ j ∈ Finset.Icc 1 N, ∫ ω, (1 - G j ω) ∂μ := by
      calc ∫ ω, (1 - prodG N ω) ∂μ
          ≤ ∫ ω, ∑ j ∈ Finset.Icc 1 N, (1 - G j ω) ∂μ :=
            integral_mono h1_sub_prodG_int hsum_int hpt
        _ = ∑ j ∈ Finset.Icc 1 N, ∫ ω, (1 - G j ω) ∂μ :=
            integral_finsetSum _ fun j _ => h1_sub_G_int j
    have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    have hlt2 : ∑ j ∈ Finset.Icc 1 N, ∫ ω, (1 - G j ω) ∂μ <
        ∑ _j ∈ Finset.Icc 1 N, (ℓ / b) * α :=
      Finset.sum_lt_sum_of_nonempty hne fun j hj => hone_sub_G_expect j (Finset.mem_Icc.mp hj).1
    have hcard : (∑ _j ∈ Finset.Icc 1 N, (ℓ / b) * α) = (N : ℝ) * α * ℓ / b := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    exact hle1.trans_lt (hlt2.trans_eq hcard)
  -- Chernoff tail bound on Ebad
  let Ebad : Set Ω := {ω | C * b * Real.sqrt N < |M N ω - M 0 ω|}
  have hEbad_ms : MeasurableSet Ebad := by
    have hm : StronglyMeasurable (fun ω => M N ω - M 0 ω) :=
      ((hM.1 N).mono (ℱ.le N)).sub ((hM.1 0).mono (ℱ.le 0))
    exact measurableSet_lt measurable_const hm.measurable.abs
  let lam : ℝ := C / (b * Real.sqrt N)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlam_pos : 0 < lam := div_pos hC (mul_pos hb hsqrtN_pos)
  have hlam_thr : lam * (C * b * Real.sqrt N) = C ^ 2 := by
    dsimp [lam]
    field_simp [hb.ne', hsqrtN_pos.ne']
  have hlam_var : (N : ℝ) * (lam ^ 2 * b ^ 2 / 2) = C ^ 2 / 2 := by
    dsimp [lam]
    have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    field_simp [hb.ne', hsqrtN_pos.ne']
    nlinarith [hsqN]
  have hEbad_ind_int : Integrable (Ebad.indicator (prodG N)) μ := by
    refine Integrable.indicator ?_ hEbad_ms
    exact Integrable.of_bound ((hprodG_sm N).mono (ℱ.le N)).aestronglyMeasurable 1
      (ae_of_all μ fun ω => by
        obtain ⟨h0, h1p⟩ := hprodG_bounds N ω
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1p)
  have hEbad_pt : ∀ ω : Ω, Real.exp (C ^ 2) * Ebad.indicator (prodG N) ω ≤
      P N lam ω + P N (-lam) ω := fun ω => by
    by_cases hω : ω ∈ Ebad
    · have hthr : C ^ 2 < lam * |M N ω - M 0 ω| := by
        rw [← hlam_thr]
        exact mul_lt_mul_of_pos_left hω hlam_pos
      have hexp_abs : Real.exp (C ^ 2) ≤
          Real.exp (lam * (M N ω - M 0 ω)) + Real.exp (-lam * (M N ω - M 0 ω)) := by
        rcases le_total 0 (M N ω - M 0 ω) with hm | hm
        · rw [abs_of_nonneg hm] at hthr
          have h1e : Real.exp (C ^ 2) ≤ Real.exp (lam * (M N ω - M 0 ω)) :=
            Real.exp_le_exp.mpr hthr.le
          linarith [Real.exp_pos (-lam * (M N ω - M 0 ω))]
        · rw [abs_of_nonpos hm, mul_neg, ← neg_mul] at hthr
          have h1e : Real.exp (C ^ 2) ≤ Real.exp (-lam * (M N ω - M 0 ω)) :=
            Real.exp_le_exp.mpr hthr.le
          linarith [Real.exp_pos (lam * (M N ω - M 0 ω))]
      rw [Set.indicator_of_mem hω]
      dsimp [P]
      nlinarith [(hprodG_bounds N ω).1]
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact add_nonneg (hP_bounds N lam ω).1 (hP_bounds N (-lam) ω).1
  have hEbad_prod_le : ∫ ω, Ebad.indicator (prodG N) ω ∂μ ≤ 2 * Real.exp (-C ^ 2 / 2) := by
    have hmul_le : Real.exp (C ^ 2) * ∫ ω, Ebad.indicator (prodG N) ω ∂μ ≤
        2 * Real.exp (C ^ 2 / 2) := by
      calc Real.exp (C ^ 2) * ∫ ω, Ebad.indicator (prodG N) ω ∂μ
          = ∫ ω, Real.exp (C ^ 2) * Ebad.indicator (prodG N) ω ∂μ := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (P N lam ω + P N (-lam) ω) ∂μ :=
            integral_mono (hEbad_ind_int.const_mul _) ((hP_int N lam).add (hP_int N (-lam))) hEbad_pt
        _ = (∫ ω, P N lam ω ∂μ) + (∫ ω, P N (-lam) ω ∂μ) :=
            integral_add (hP_int N lam) (hP_int N (-lam))
        _ ≤ Real.exp ((N : ℝ) * (lam ^ 2 * b ^ 2 / 2)) +
              Real.exp ((N : ℝ) * ((-lam) ^ 2 * b ^ 2 / 2)) :=
            add_le_add (hP_expect_le N lam) (hP_expect_le N (-lam))
        _ = 2 * Real.exp (C ^ 2 / 2) := by
            rw [neg_sq, hlam_var]; ring
    have hexp_pos : 0 < Real.exp (C ^ 2) := Real.exp_pos _
    calc ∫ ω, Ebad.indicator (prodG N) ω ∂μ
        = (Real.exp (C ^ 2))⁻¹ * (Real.exp (C ^ 2) * ∫ ω, Ebad.indicator (prodG N) ω ∂μ) := by
          field_simp [hexp_pos.ne']
      _ ≤ (Real.exp (C ^ 2))⁻¹ * (2 * Real.exp (C ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hexp_pos.le)
      _ = 2 * Real.exp (-C ^ 2 / 2) := by
          rw [← Real.exp_neg]
          have hexp_eq : Real.exp (-(C ^ 2)) * Real.exp (C ^ 2 / 2) = Real.exp (-C ^ 2 / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
  have hreal_lt : μ.real Ebad < 2 * Real.exp (-C ^ 2 / 2) + (N : ℝ) * α * ℓ / b := by
    have hsplit_ind : ∀ ω : Ω, Ebad.indicator (fun _ => (1 : ℝ)) ω ≤
        Ebad.indicator (prodG N) ω + (1 - prodG N ω) := fun ω => by
      by_cases hω : ω ∈ Ebad <;> simp [hω, (hprodG_bounds N ω).2]
    have hind_int : Integrable (Ebad.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hEbad_ms
    calc μ.real Ebad
        = ∫ ω, Ebad.indicator (fun _ => (1 : ℝ)) ω ∂μ := (integral_indicator_one hEbad_ms).symm
      _ ≤ ∫ ω, (Ebad.indicator (prodG N) ω + (1 - prodG N ω)) ∂μ :=
          integral_mono hind_int (hEbad_ind_int.add h1_sub_prodG_int) hsplit_ind
      _ = (∫ ω, Ebad.indicator (prodG N) ω ∂μ) + ∫ ω, (1 - prodG N ω) ∂μ :=
          integral_add hEbad_ind_int h1_sub_prodG_int
      _ < 2 * Real.exp (-C ^ 2 / 2) + (N : ℝ) * α * ℓ / b :=
          add_lt_add_of_le_of_lt hEbad_prod_le hone_sub_prodG_lt
  have hR_pos : 0 < 2 * Real.exp (-C ^ 2 / 2) + (N : ℝ) * α * ℓ / b := by
    have h1pos : 0 < 2 * Real.exp (-C ^ 2 / 2) := mul_pos two_pos (Real.exp_pos _)
    have h2nonneg : 0 ≤ (N : ℝ) * α * ℓ / b := by
      have hℓ0 : 0 ≤ ℓ := hb.le.trans hℓ
      positivity
    linarith
  have hlt_enn : ENNReal.ofReal (μ.real Ebad) <
      ENNReal.ofReal (2 * Real.exp (-C ^ 2 / 2) + (N : ℝ) * α * ℓ / b) :=
    (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hreal_lt
  simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ Ebad)] using hlt_enn
