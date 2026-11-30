-- Prove2me | solution 1 for FoundationsRL.StatLearning.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:38:31.728465+00:00
-- url     : https://prove2.me/submissions/84f2b803-8f93-476b-b687-ae69d11e85df

import Mathlib
open MeasureTheory ProbabilityTheory

namespace FoundationsRL.StatLearning.L5Aux

lemma exp_le_quad_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let k : ℝ → ℝ := fun x => x ^ 2 / 2 + 1 + x - Real.exp x
  have hk : ∀ y, HasDerivAt k (y + 1 - Real.exp y) y := by
    intro y
    have h := ((((hasDerivAt_pow 2 y).div_const 2).add_const 1).add (hasDerivAt_id y)).sub
      (Real.hasDerivAt_exp y)
    exact h.congr_deriv (by norm_num [Pi.sub_apply] <;> ring)
  have hanti : Antitone k := antitone_of_deriv_nonpos (fun y => (hk y).differentiableAt)
    (fun y => by rw [(hk y).deriv]; linarith [Real.add_one_le_exp y])
  have := hanti hx
  simp only [k] at this
  norm_num at this
  linarith

lemma exp_cubic_pos {x : ℝ} (hx : 0 ≤ x) :
    2 * (3 - x) * (Real.exp x - 1 - x) ≤ 3 * x ^ 2 := by
  let p : ℝ → ℝ := fun x => 2 * x + 4 - 4 * Real.exp x + 2 * x * Real.exp x
  let h : ℝ → ℝ := fun x => 3 * x ^ 2 - 2 * (3 - x) * (Real.exp x - 1 - x)
  have hp : ∀ y, HasDerivAt p (2 - 2 * Real.exp y + 2 * y * Real.exp y) y := by
    intro y
    have h1 := (((hasDerivAt_id y).const_mul 2).add_const 4).sub
      ((Real.hasDerivAt_exp y).const_mul 4)
    have h2 := ((hasDerivAt_id y).const_mul 2).mul (Real.hasDerivAt_exp y)
    exact (h1.add h2).congr_deriv (by norm_num [Pi.sub_apply] <;> ring)
  have hh : ∀ y, HasDerivAt h (p y) y := by
    intro y
    have h1 := (hasDerivAt_pow 2 y).const_mul 3
    have h2 := (((hasDerivAt_const y (3:ℝ)).sub (hasDerivAt_id y)).const_mul 2).mul
      (((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y))
    exact (h1.sub h2).congr_deriv (by simp only [p, Pi.sub_apply, id]; ring)
  have hpmono : Monotone p := monotone_of_deriv_nonneg (fun y => (hp y).differentiableAt)
    (fun y => by
      rw [(hp y).deriv]
      have e1 := Real.add_one_le_exp (-y)
      have e2 : (1 - y) * Real.exp y ≤ 1 := by
        have := mul_le_mul_of_nonneg_right e1 (Real.exp_pos y).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, show -y + 1 = 1 - y by ring] at this
        exact this
      nlinarith)
  have hp0 : p 0 = 0 := by norm_num [p]
  have hhmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hh y).continuousAt.continuousWithinAt)
      (fun y _ => (hh y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hh y).deriv, ← hp0]
    exact hpmono (le_of_lt hy)
  have := hhmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [h] at this
  norm_num at this
  linarith

/-- Bernstein-type scalar bound: for `|x| ≤ a < 3`, `e^x ≤ 1 + x + x²/(2(1 - a/3))`. -/
lemma exp_le_bernstein {x a : ℝ} (ha : a < 3) (hx : |x| ≤ a) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - a / 3)) := by
  have hd : 0 < 1 - a / 3 := by linarith
  have hxa := abs_le.1 hx
  have he := Real.add_one_le_exp x
  suffices (Real.exp x - 1 - x) * (2 * (1 - a / 3)) ≤ x ^ 2 by
    have : Real.exp x - 1 - x ≤ x ^ 2 / (2 * (1 - a / 3)) := by
      rw [le_div_iff₀ (by positivity)]; exact this
    linarith
  rcases le_or_gt 0 x with h0 | h0
  · have := exp_cubic_pos h0
    nlinarith
  · have := exp_le_quad_of_nonpos h0.le
    have ha0 : 0 ≤ a := le_trans (abs_nonneg x) hx
    nlinarith

/-- One-sample sub-gamma bound on the moment generating function. -/
lemma mgf_bernstein {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : AEMeasurable W μ) (B : ℝ) (hB : ∀ᵐ ω ∂μ, |W ω| ≤ B)
    (hmean : ∫ ω, W ω ∂μ = 0) (l : ℝ) (hl : 0 ≤ l) (hlB : l * B < 3) :
    Integrable (fun ω => Real.exp (l * W ω)) μ ∧
    ∫ ω, Real.exp (l * W ω) ∂μ ≤
      Real.exp (l ^ 2 * (∫ ω, W ω ^ 2 ∂μ) / (2 * (1 - l * B / 3))) := by
  have hd : 0 < 1 - l * B / 3 := by linarith
  have hWi : Integrable W μ := by
    refine Integrable.of_mem_Icc (-B) B hW ?_
    filter_upwards [hB] with ω h using abs_le.1 h
  have hW2 : Integrable (fun ω => W ω ^ 2) μ := by
    refine Integrable.of_mem_Icc 0 (B ^ 2) (hW.pow_const 2) ?_
    filter_upwards [hB] with ω h
    exact ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2⟩
  have hI : Integrable (fun ω => Real.exp (l * W ω)) μ := by
    refine Integrable.of_mem_Icc 0 (Real.exp (l * B))
      (Real.measurable_exp.comp_aemeasurable (hW.const_mul l)) ?_
    filter_upwards [hB] with ω h
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
    have := (abs_le.1 h).2
    nlinarith
  refine ⟨hI, ?_⟩
  have hpt : ∀ᵐ ω ∂μ, Real.exp (l * W ω) ≤
      1 + l * W ω + l ^ 2 / (2 * (1 - l * B / 3)) * W ω ^ 2 := by
    filter_upwards [hB] with ω h
    have hx : |l * W ω| ≤ l * B := by
      rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left h hl
    have := exp_le_bernstein hlB hx
    have e : (l * W ω) ^ 2 / (2 * (1 - l * B / 3)) = l ^ 2 / (2 * (1 - l * B / 3)) * W ω ^ 2 := by
      ring
    linarith
  have hR : Integrable (fun ω => 1 + l * W ω + l ^ 2 / (2 * (1 - l * B / 3)) * W ω ^ 2) μ :=
    ((integrable_const 1).add (hWi.const_mul l)).add (hW2.const_mul _)
  calc ∫ ω, Real.exp (l * W ω) ∂μ
      ≤ ∫ ω, (1 + l * W ω + l ^ 2 / (2 * (1 - l * B / 3)) * W ω ^ 2) ∂μ :=
        integral_mono_ae hI hR hpt
    _ = l ^ 2 * (∫ ω, W ω ^ 2 ∂μ) / (2 * (1 - l * B / 3)) + 1 := by
        have J1 : Integrable (fun ω => 1 + l * W ω) μ := (integrable_const 1).add (hWi.const_mul l)
        have J2 : Integrable (fun ω => l ^ 2 / (2 * (1 - l * B / 3)) * W ω ^ 2) μ :=
          hW2.const_mul _
        have J3 : Integrable (fun ω => l * W ω) μ := hWi.const_mul l
        rw [integral_add J1 J2, integral_add (integrable_const 1) J3, integral_const_mul,
          integral_const_mul, hmean]
        simp; ring
    _ ≤ _ := Real.add_one_le_exp _

end FoundationsRL.StatLearning.L5Aux

open FoundationsRL.StatLearning.L5Aux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (T : ℕ) (hT : 0 < T) (Zs : Fin T → Ω → ℝ) (hindep : iIndepFun Zs μ)
    (hid : ∀ i, IdentDistrib (Zs i) Z μ μ)
    (σ B : ℝ) (hσ : 0 ≤ σ) (hvar : variance Z μ = σ ^ 2)
    (hB : ∀ᵐ ω ∂μ, |Z ω - ∫ ω', Z ω' ∂μ| ≤ B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | (1 / (T : ℝ)) * ∑ i, Zs i ω - ∫ ω', Z ω' ∂μ ≤
      σ * Real.sqrt (2 * Real.log (1 / δ) / (T : ℝ)) +
        B * Real.log (1 / δ) / (3 * (T : ℝ))} := by
  set m := ∫ ω', Z ω' ∂μ with hm
  set t := Real.log (1 / δ) with ht
  have htpos : 0 < t := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hZm : AEMeasurable Z μ := (hid ⟨0, hT⟩).aemeasurable_snd
  have hB0 : 0 ≤ B := by
    obtain ⟨ω, hω⟩ := hB.exists
    exact (abs_nonneg _).trans hω
  set A := {ω | (1 / (T : ℝ)) * ∑ i, Zs i ω - m ≤
      σ * Real.sqrt (2 * t / (T : ℝ)) + B * t / (3 * (T : ℝ))} with hA
  -- complement reduction
  have hcompl : 1 ≤ μ.real A + μ.real Aᶜ := by
    have := measureReal_union_le (μ := μ) A Aᶜ
    rw [Set.union_compl_self, probReal_univ] at this
    exact this
  suffices hAc : μ.real Aᶜ ≤ δ by linarith
  set W : Ω → ℝ := fun ω => Z ω - m with hW
  have hWm : AEMeasurable W μ := hZm.sub_const m
  have hWB : ∀ᵐ ω ∂μ, |W ω| ≤ B := hB
  have hWi : Integrable W μ := by
    refine Integrable.of_mem_Icc (-B) B hWm ?_
    filter_upwards [hB] with ω h using abs_le.1 h
  have hZi : Integrable Z μ := by
    have : Z = fun ω => W ω + m := by funext ω; simp [W]
    rw [this]; exact hWi.add (integrable_const m)
  have hWmean : ∫ ω, W ω ∂μ = 0 := by
    simp only [W]; rw [integral_sub hZi (integrable_const m)]; simp [m]
  have hWvar : ∫ ω, W ω ^ 2 ∂μ = σ ^ 2 := by
    rw [← hvar, variance_eq_integral hZm]
  have hidW : ∀ i, IdentDistrib (fun ω => Zs i ω - m) W μ μ := fun i =>
    (hid i).comp (u := fun u => u - m) (measurable_id.sub_const m)
  have hsum : ∀ ω, ∑ i, (Zs i ω - m) = ∑ i, Zs i ω - T * m := by
    intro ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu0 : 0 ≤ σ * Real.sqrt (2 * t / (T : ℝ)) + B * t / (3 * (T : ℝ)) := by positivity
  rcases hσ.eq_or_lt with hσ0 | hσpos
  · -- degenerate case: Z is a.s. constant
    subst hσ0
    have hW0 : ∀ᵐ ω ∂μ, W ω = 0 := by
      have h2 : ∫ ω, W ω ^ 2 ∂μ = 0 := by rw [hWvar]; ring
      have hW2 : Integrable (fun ω => W ω ^ 2) μ := by
        refine Integrable.of_mem_Icc 0 (B ^ 2) (hWm.pow_const 2) ?_
        filter_upwards [hB] with ω h
        exact ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2⟩
      have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (W ω)) hW2).1 h2
      filter_upwards [this] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂μ, ∀ i, Zs i ω - m = 0 := by
      rw [ae_all_iff]
      intro i
      exact (hidW i).symm.ae_snd (p := fun u => u = 0) (measurableSet_singleton 0) hW0
    have hnull : μ Aᶜ = 0 := by
      have h : ∀ᵐ ω ∂μ, ω ∈ A := by
        filter_upwards [hall] with ω hω
        have : ∑ i, Zs i ω = ∑ _i : Fin T, m := Finset.sum_congr rfl fun i _ => by linarith [hω i]
        show (1 / (T : ℝ)) * ∑ i, Zs i ω - m ≤ _
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        norm_num; exact mul_nonneg htpos.le hB0
      exact ae_iff.1 h
    rw [measureReal_def, hnull]; simp; exact hδ0.le
  · -- main case
    set r := Real.sqrt (2 * t / (T : ℝ)) with hr
    have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : (T : ℝ) * r ^ 2 = 2 * t := by
      rw [hr, Real.sq_sqrt (by positivity)]; field_simp
    set D := 3 * σ + B * r with hD
    have hDpos : 0 < D := by positivity
    set l := 3 * r / D with hl
    have hl0 : 0 ≤ l := by positivity
    have hlB : l * B < 3 := by
      rw [hl, div_mul_eq_mul_div, div_lt_iff₀ hDpos]; nlinarith
    set U := (T : ℝ) * (σ * r + B * t / (3 * (T : ℝ))) with hU
    set Wf : Fin T → Ω → ℝ := fun i ω => Zs i ω - m with hWf
    have hsub : Aᶜ ⊆ {ω | U ≤ (∑ i, Wf i) ω} := by
      intro ω hω
      simp only [hA, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
      simp only [Set.mem_setOf_eq, Finset.sum_apply, hWf]
      rw [hsum ω, hU]
      have := (mul_lt_mul_of_pos_left hω hTpos)
      have e : (T : ℝ) * ((1 / (T : ℝ)) * ∑ i, Zs i ω - m) = ∑ i, Zs i ω - T * m := by
        field_simp
      linarith
    have hmgfW := mgf_bernstein μ W hWm B hWB hWmean l hl0 hlB
    rw [hWvar] at hmgfW
    have hindW : iIndepFun Wf μ :=
      hindep.comp (fun _ u => u - m) (fun _ => measurable_id.sub_const m)
    have hmgfi : ∀ i, mgf (Wf i) μ l = mgf W μ l := fun i =>
      ((hidW i).comp (u := fun u => Real.exp (l * u)) (by fun_prop)).integral_eq
    have hprod : mgf (∑ i, Wf i) μ l = (mgf W μ l) ^ T := by
      rw [hindW.mgf_sum₀ (fun i => (hidW i).aemeasurable_fst) Finset.univ]
      simp [hmgfi]
    have hmpos : 0 < mgf W μ l := mgf_pos hmgfW.1
    have hSint : Integrable (fun ω => Real.exp (l * (∑ i, Wf i) ω)) μ := by
      refine Integrable.of_integral_ne_zero ?_
      have : ∫ ω, Real.exp (l * (∑ i, Wf i) ω) ∂μ = mgf (∑ i, Wf i) μ l := rfl
      rw [this, hprod]; exact (pow_pos hmpos T).ne'
    have hch := measure_ge_le_exp_mul_mgf U hl0 hSint
    rw [hprod] at hch
    have hψ : mgf W μ l ^ T ≤ Real.exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * B / 3))) ^ T :=
      pow_le_pow_left₀ hmpos.le hmgfW.2 T
    have hid2 : -l * U + T * (l ^ 2 * σ ^ 2 / (2 * (1 - l * B / 3))) = -t := by
      have h1 : 1 - l * B / 3 = 3 * σ / D := by rw [hl, hD]; field_simp; ring
      rw [h1, hl, hU, hD]
      field_simp
      linear_combination (-3 * σ) * hr2
    calc μ.real Aᶜ ≤ μ.real {ω | U ≤ (∑ i, Wf i) ω} := measureReal_mono hsub
      _ ≤ Real.exp (-l * U) * mgf W μ l ^ T := hch
      _ ≤ Real.exp (-l * U) * Real.exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * B / 3))) ^ T :=
          mul_le_mul_of_nonneg_left hψ (Real.exp_pos _).le
      _ = Real.exp (-t) := by rw [← Real.exp_nat_mul, ← Real.exp_add, hid2]
      _ = δ := by rw [ht, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
