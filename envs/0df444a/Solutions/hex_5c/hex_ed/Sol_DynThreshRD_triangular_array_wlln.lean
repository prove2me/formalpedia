-- Prove2me | solution 1 for DynThreshRD.triangular_array_wlln
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:01.126727+00:00
-- url     : https://prove2.me/submissions/0997adac-4e0b-4431-b244-8969dac993a8

import Definitions.hex_e1.hex_a2.Def_DynThreshRD_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset DynThreshRD
open scoped ENNReal Topology

private lemma bound_row {n : ℕ} (hn : 0 < (n : ℝ)) {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → α) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y N : α → ℝ) (hy : Measurable Y) (hN : Measurable N) (hd : ∀ x, |Y x| ≤ N x)
    {C ε B κ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hB : 0 < B) (hk : 0 < κ) (hk' : κ ≤ ε/2)
    (h1 : ∀ i, ∫⁻ ω, ENNReal.ofReal (N (X i ω)) ∂μ ≤ ENNReal.ofReal C)
    (h2 : ∀ i, ∫⁻ ω in {ω | B * (n : ℝ) < N (X i ω)}, ENNReal.ofReal (N (X i ω)) ∂μ ≤
      ENNReal.ofReal κ) :
    μ.real {ω | ε ≤ |(1 / (n : ℝ)) * ∑ i, (Y (X i ω) - ∫ w, Y (X i w) ∂μ)|} ≤
      4 * B * C / ε ^ 2 + κ / B := by
  let D := B * (n : ℝ)
  have hD : 0 < D := mul_pos hB hn
  let E := fun i => {ω | D < N (X i ω)}
  have hE (i) : MeasurableSet (E i) := measurableSet_lt measurable_const (hN.comp (hm i))
  let g := fun i ω => N (X i ω)
  let x := fun i ω => Y (X i ω)
  have hg (i) : Measurable (g i) := hN.comp (hm i)
  have hpos (i ω) : 0 ≤ g i ω := (abs_nonneg _).trans (hd (X i ω))
  have hgi (i) : Integrable (g i) μ := by
    refine ⟨(hg i).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simp_rw [fun ω => Real.enorm_of_nonneg (hpos i ω)]
    exact (h1 i).trans_lt ENNReal.ofReal_lt_top
  have hxi (i) : Integrable (x i) μ := by
    apply (hgi i).mono' (hy.comp (hm i)).aestronglyMeasurable
    exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hd _
  have hg1 (i) : (∫ ω, g i ω ∂μ) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hpos i)) (hg i).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC.le (h1 i)
  have hg2 (i) : (∫ ω in E i, g i ω ∂μ) ≤ κ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hpos i)) (hg i).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hk.le (h2 i)
  have hbad : μ.real (⋃ i, E i) ≤ κ / B := by
    refine (measureReal_iUnion_fintype_le E).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, κ / D := by
        apply sum_le_sum
        intro i _
        apply (le_div_iff₀ hD).mpr
        have hh := setIntegral_mono_on (μ := μ) (f := fun _ => D)
          (integrable_const D).integrableOn (hgi i).integrableOn (hE i) (fun ω h => le_of_lt h)
        rw [setIntegral_const, smul_eq_mul] at hh
        exact hh.trans (hg2 i)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, D]; field_simp
  let clip := fun z => if D < N z then 0 else Y z
  let Z := fun i => clip ∘ X i
  have hz : Measurable clip := Measurable.ite (measurableSet_lt measurable_const hN) measurable_const hy
  have hzB (i ω) : |Z i ω| ≤ D ∧ |Z i ω| ≤ g i ω := by
    change |if D < g i ω then 0 else x i ω| ≤ D ∧ |if D < g i ω then 0 else x i ω| ≤ g i ω
    split
    · rw [abs_zero]; exact ⟨hD.le, hpos i ω⟩
    · rename_i hnD
      exact ⟨(hd _).trans (le_of_not_gt hnD), hd _⟩
  have hz2 (i) : MemLp (Z i) 2 μ := MemLp.of_bound (hz.comp (hm i)).aestronglyMeasurable D
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hzB i ω).1)
  have hvar (i) : variance (Z i) μ ≤ D * C := by
    refine (variance_le_expectation_sq (hz2 i).1).trans ?_
    calc
      _ ≤ ∫ ω, D * g i ω ∂μ := by
        apply integral_mono (hz2 i).integrable_sq ((hgi i).const_mul D)
        intro ω
        change Z i ω ^ 2 ≤ D * g i ω
        rw [← sq_abs, sq]
        exact mul_le_mul (hzB i ω).1 (hzB i ω).2 (abs_nonneg _) hD.le
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hg1 i) hD.le
  let S := ∑ i, Z i
  have hv : variance S μ ≤ (n : ℝ) * (D * C) := by
    have hp : Set.Pairwise (↑(univ : Finset (Fin n))) (fun i j => IndepFun (Z i) (Z j) μ) :=
      fun _ _ _ _ hij => (hi.indepFun hij).comp hz hz
    unfold S
    rw [IndepFun.variance_sum (fun i _ => hz2 i) hp]
    simpa using (sum_le_sum (s := univ) (fun i _ => hvar i))
  let A := {ω | ε * (n : ℝ) / 2 ≤ |S ω - ∫ w, S w ∂μ|}
  have hA : μ.real A ≤ 4 * B * C / ε ^ 2 := by
    have hS : MemLp S 2 μ := memLp_finsetSum' _ (fun i _ => hz2 i)
    have hh := meas_ge_le_variance_div_sq hS (show 0 < ε * (n : ℝ) / 2 by positivity)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hh.trans (ENNReal.ofReal_le_ofReal ?_))
    refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
    unfold D; field_simp; ring
  have hb (i) : |(∫ w, Z i w ∂μ) - ∫ w, x i w ∂μ| ≤ κ := by
    rw [← integral_sub ((hz2 i).integrable (by norm_num)) (hxi i), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdiff : Integrable (fun w => Z i w - x i w) μ :=
      ((hz2 i).integrable (by norm_num)).sub (hxi i)
    refine (integral_mono hdiff.norm ((hgi i).indicator (hE i)) ?_).trans ?_
    · intro w
      change ‖(if D < N (X i w) then 0 else x i w) - x i w‖ ≤ (E i).indicator (g i) w
      by_cases e : D < N (X i w)
      · rw [if_pos e, Set.indicator_of_mem (show w ∈ E i from e), zero_sub, norm_neg, Real.norm_eq_abs]
        exact hd _
      · rw [if_neg e, Set.indicator_of_notMem (show w ∉ E i from e), sub_self, norm_zero]
    · rw [integral_indicator (hE i)]; exact hg2 i
  have hsub : {ω | ε ≤ |(1 / (n : ℝ)) * ∑ i, (x i ω - ∫ w, x i w ∂μ)|} ⊆ A ∪ ⋃ i, E i := by
    intro ω hω
    by_cases e : ω ∈ ⋃ i, E i
    · exact Or.inr e
    left
    have he (i) : Z i ω = x i ω := by
      have : ¬D < N (X i ω) := fun h => e (Set.mem_iUnion.mpr ⟨i, h⟩)
      exact if_neg this
    have hsum : S ω = ∑ i, x i ω := by simp only [S, Finset.sum_apply, he]
    have hmean : (∫ w, S w ∂μ) = ∑ i, ∫ w, Z i w ∂μ := by
      simp only [S, Finset.sum_apply]
      exact integral_finsetSum _ fun i _ => (hz2 i).integrable (by norm_num)
    have hb' : |(∫ w, S w ∂μ) - ∑ i, ∫ w, x i w ∂μ| ≤ (n : ℝ) * (ε / 2) := by
      rw [hmean, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => (hb i).trans hk')).trans_eq
        (by simp))
    simp only [Set.mem_ofPred_eq, one_div, inv_mul_eq_div, abs_div, abs_of_pos hn,
      le_div_iff₀ hn, sum_sub_distrib, ← hsum] at hω
    have ht := abs_sub_le (S ω) (∫ w, S w ∂μ) (∑ i, ∫ w, x i w ∂μ)
    change ε * (n : ℝ) / 2 ≤ |S ω - ∫ w, S w ∂μ|
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hA hbad))

theorem solution (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Fin n → Ω n → (Fin p → Fin q → ℝ))
    (hmeas : ∀ n i, Measurable (X n i))
    (hind : ∀ n, iIndepFun (X n) (μ n))
    (hid : ∀ n (i j : Fin n), IdentDistrib (X n i) (X n j) (μ n) (μ n))
    (N : (Fin p → Fin q → ℝ) → ℝ) (hNm : Measurable N)
    (hdom : ∀ (A : (Fin p → Fin q → ℝ)) a b, |A a b| ≤ N A)
    (hsup : ∃ C : ℝ, ∀ n (i : Fin n), ∫⁻ ω, ENNReal.ofReal (N (X n i ω)) ∂(μ n) ≤ ENNReal.ofReal C)
    (htail : ∀ ε > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ i : Fin n,
      ∫⁻ ω in {ω | ε * (n : ℝ) < N (X n i ω)}, ENNReal.ofReal (N (X n i ω)) ∂(μ n) ≤
        ENNReal.ofReal δ) :
    ∀ a b, ConvInProb μ
      (fun n ω => (1 / (n : ℝ)) * ∑ i, (X n i ω a b - ∫ ω', X n i ω' a b ∂(μ n))) 0 := by
  intro a b ε hε
  obtain ⟨C₀, hsup⟩ := hsup
  let C := |C₀| + 1
  have hC : 0 < C := by unfold C; positivity
  let E := fun n : ℕ => {ω | ε ≤ |(1 / (n : ℝ)) * ∑ i, (X n i ω a b - ∫ w, X n i w a b ∂μ n)|}
  have ht : Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => Eventually.of_forall (fun _ => hx.trans_le measureReal_nonneg), ?_⟩
    intro u hu
    let B := u * ε ^ 2 / (12 * C)
    have hB : 0 < B := by unfold B; positivity
    let κ := min (u * B / 3) (ε / 2)
    have hk : 0 < κ := lt_min (by positivity) (by positivity)
    filter_upwards [eventually_gt_atTop (0 : ℕ), htail B hB κ hk] with n hn htail'
    refine (bound_row (by exact_mod_cast hn : 0 < (n : ℝ)) (μ n) (X n) (hmeas n) (hind n)
      (fun A => A a b) N (by fun_prop) hNm (fun A => hdom A a b) hC hε hB hk (min_le_right _ _)
      (fun i => (hsup n i).trans (ENNReal.ofReal_le_ofReal (by unfold C; linarith [le_abs_self C₀])))
      htail').trans_lt ?_
    have hfirst : 4 * B * C / ε ^ 2 = u / 3 := by unfold B; field_simp; ring
    have hsecond : κ / B ≤ u / 3 := (div_le_iff₀ hB).mpr (by
      exact (min_le_left _ _).trans_eq (by ring))
    linarith
  have hres := ENNReal.tendsto_ofReal ht
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero] at hres
  simpa only [sub_zero] using hres
