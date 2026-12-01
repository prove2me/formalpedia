-- Prove2me | solution 1 for MFIrrev.Equilibrium.theorem_2_4_ii_tail
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:59:35.060874+00:00
-- url     : https://prove2.me/submissions/6965ed07-c207-4f98-981b-a7486b2f5406
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_a9.hex_08.Thm_MFIrrev_Equilibrium_proposition_4_6
import Theorems.hex_d3.hex_b6.Thm_MFIrrev_Equilibrium_PiCDF_monotone_nonneg
import Theorems.hex_7e.hex_8d.Thm_MFIrrev_Equilibrium_Sys431_signs

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Interval

namespace MFIrrevTail

open MFIrrev.Equilibrium

/-- Weak limits are unique. -/
lemma limitLaw_unique (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (x : ℝ) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (μ μ' : Measure (ℝ × Fin 2))
    (h : HasLimitLaw m P S x i I μ) (h' : HasLimitLaw m P S x i I μ') : μ = μ' := by
  obtain ⟨hμ, hl⟩ := h
  obtain ⟨hμ', hl'⟩ := h'
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure
    (fun f => tendsto_nhds_unique (hl f) (hl' f))

/-- The regime-`j` marginal of `μ` on the capacity axis. -/
noncomputable def marg (μ : Measure (ℝ × Fin 2)) (j : Fin 2) : Measure ℝ :=
  Measure.map Prod.fst (μ.restrict {z | z.2 = j})

lemma meas_set (j : Fin 2) : MeasurableSet {z : ℝ × Fin 2 | z.2 = j} :=
  measurable_snd (measurableSet_singleton j)

lemma marg_apply (μ : Measure (ℝ × Fin 2)) (j : Fin 2) (s : Set ℝ) (hs : MeasurableSet s) :
    marg μ j s = μ (s ×ˢ {j}) := by
  rw [marg, Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  congr 1

lemma exp_log_eq (α t a : ℝ) (ht : 0 < t) (ha : 0 < a) :
    Real.exp (α * (Real.log t - Real.log a)) = (a ^ α)⁻¹ * t ^ α := by
  rw [← Real.log_div ht.ne' ha.ne', mul_comm, ← Real.rpow_def_of_pos (div_pos ht ha),
    Real.div_rpow ht.le ha.le]
  ring

lemma tendsto_exp_tail (θ c : ℝ) (hθ : θ < 0) :
    Tendsto (fun y : ℝ => Real.exp (θ * (Real.log y - c))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y - c) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-c) Real.tendsto_log_atTop
  exact Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg hθ)

/-- Total mass, `ν(Ici y)` and `F ≤ L` from a CDF on `(0,∞)`. -/
lemma ici_of_cdf (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℝ → ℝ) (L : ℝ)
    (hF : ∀ y, 0 < y → ν (Iic y) = ENNReal.ofReal (F y))
    (hF0 : ∀ y, 0 ≤ F y) (hlim : Tendsto F atTop (𝓝 L)) (y : ℝ) (hy : 0 < y)
    (hc : ContinuousAt F y) :
    ν (Ici y) = ENNReal.ofReal (L - F y) ∧ 0 ≤ L - F y := by
  have huniv : ν univ = ENNReal.ofReal L := by
    have h1 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ν (⋃ n : ℕ, Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop (fun a b hab => Iic_subset_Iic.2 (by exact_mod_cast hab))
    have hU : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      apply eq_univ_of_forall; intro y
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [hU] at h1
    have h2 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ENNReal.ofReal L)) := by
      have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (F n)) atTop (𝓝 (ENNReal.ofReal L)) :=
        (ENNReal.continuous_ofReal.tendsto L).comp (hlim.comp tendsto_natCast_atTop_atTop)
      apply h3.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hF n (by exact_mod_cast hn)]
    exact tendsto_nhds_unique h1 h2
  have hL0 : 0 ≤ L := ge_of_tendsto' hlim hF0
  have hFL : F y ≤ L := by
    have : ν (Iic y) ≤ ν univ := measure_mono (subset_univ _)
    rw [hF y hy, huniv] at this
    exact (ENNReal.ofReal_le_ofReal_iff hL0).1 this
  -- `ν (Iio y) = F y` by left continuity
  have hIio : ν (Iio y) = ENNReal.ofReal (F y) := by
    set u : ℕ → ℝ := fun n => y - 1 / ((n : ℝ) + 1) with hu
    have hmono : Monotone u := by
      intro a b hab
      simp only [hu]
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hUn : (⋃ n : ℕ, Iic (u n)) = Iio y := by
      ext t
      simp only [mem_iUnion, mem_Iic, mem_Iio, hu]
      constructor
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
    have h1 : Tendsto (fun n : ℕ => ν (Iic (u n))) atTop (𝓝 (ν (Iio y))) := by
      rw [← hUn]
      exact tendsto_measure_iUnion_atTop (fun a b hab => Iic_subset_Iic.2 (hmono hab))
    have hut : Tendsto u atTop (𝓝 y) := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [hu] using (tendsto_const_nhds (x := y)).sub this
    have h2 : Tendsto (fun n : ℕ => ν (Iic (u n))) atTop (𝓝 (ENNReal.ofReal (F y))) := by
      have h3 : Tendsto (fun n => ENNReal.ofReal (F (u n))) atTop (𝓝 (ENNReal.ofReal (F y))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (hc.tendsto.comp hut)
      apply h3.congr'
      have hev : ∀ᶠ n in atTop, 0 < u n := hut.eventually (lt_mem_nhds hy)
      filter_upwards [hev] with n hn
      rw [hF _ hn]
    exact tendsto_nhds_unique h1 h2
  refine ⟨?_, sub_nonneg.2 hFL⟩
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), huniv, hIio,
    ENNReal.ofReal_sub _ (hF0 y)]

theorem main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha0 : 0 < a 0) (ha01 : a 0 < a 1)
    (θ1 θ2 : ℝ) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0) (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (A1 A2 B1 B2 : ℝ)
    (hsys : Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2)
    (hsys_unique : ∀ A1' A2' B1' B2' : ℝ,
      Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∀ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ →
      ∃ C : ℝ, 0 < C ∧
        Tendsto (fun y : ℝ => (μ {z | y ≤ z.1}).toReal / y ^ θ2) atTop (𝓝 C) := by
  intro μ hμ
  obtain ⟨μ', hμ', hcdf, hzero⟩ := proposition_4_6 m hδ hσ hp P S hS a ha0 ha01 θ1 θ2 hθ12 hθ2
    hroot1 hroot2 A1 A2 B1 B2 hsys hsys_unique x hx i
  have hEq : μ' = μ := limitLaw_unique m P S x i _ μ' μ hμ' hμ
  subst hEq
  haveI : IsProbabilityMeasure μ' := hμ.1
  have ha1 : 0 < a 1 := ha0.trans ha01
  have hb : Real.log (a 0) < Real.log (a 1) := Real.log_lt_log ha0 ha01
  obtain ⟨hA1, hB2, hZ, hY, hφ1, hφ2⟩ := Sys431_signs m hδ hσ hp (Real.log (a 0)) (Real.log (a 1))
    θ1 θ2 A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys
  have hmono := PiCDF_monotone_nonneg m hδ hσ hp (Real.log (a 0)) (Real.log (a 1)) θ1 θ2
    A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys
  have hfin : ∀ j, IsFiniteMeasure (marg μ' j) := fun j => by unfold marg; infer_instance
  set F : Fin 2 → ℝ → ℝ := fun j t =>
    PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log t) j with hFdef
  set G0 : ℝ → ℝ := fun t => B1 * Real.exp (θ1 * (Real.log t - Real.log (a 1)))
    + B2 * Real.exp (θ2 * (Real.log t - Real.log (a 1))) + piStat m 0 with hG0
  set G1 : ℝ → ℝ := fun t => -B1 * phi1i m θ1 * Real.exp (θ1 * (Real.log t - Real.log (a 1)))
    - B2 * phi1i m θ2 * Real.exp (θ2 * (Real.log t - Real.log (a 1))) + piStat m 1 with hG1
  have hF0 : ∀ t, a 1 < t → F 0 t = G0 t := by
    intro t ht
    have hl : Real.log (a 1) < Real.log t := Real.log_lt_log ha1 ht
    show (if Real.log t ≤ Real.log (a 0) then 0 else if Real.log t < Real.log (a 1) then _ else _)
      = _
    rw [if_neg (by linarith), if_neg (by linarith)]
  have hF1 : ∀ t, a 1 < t → F 1 t = G1 t := by
    intro t ht
    have hl : Real.log (a 1) < Real.log t := Real.log_lt_log ha1 ht
    show (if Real.log t ≤ Real.log (a 1) then 0 else _) = _
    rw [if_neg (by linarith)]
  have lim0 : Tendsto (F 0) atTop (𝓝 (piStat m 0)) := by
    have h := (((tendsto_exp_tail θ1 (Real.log (a 1)) (by linarith)).const_mul B1).add
      ((tendsto_exp_tail θ2 (Real.log (a 1)) hθ2).const_mul B2)).add_const (piStat m 0)
    simp only [mul_zero, add_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (a 1)] with y hy
    exact (hF0 y hy).symm
  have lim1 : Tendsto (F 1) atTop (𝓝 (piStat m 1)) := by
    have h := (((tendsto_exp_tail θ1 (Real.log (a 1)) (by linarith)).const_mul
      (-B1 * phi1i m θ1)).sub ((tendsto_exp_tail θ2 (Real.log (a 1)) hθ2).const_mul
        (B2 * phi1i m θ2))).add_const (piStat m 1)
    simp only [mul_zero, sub_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (a 1)] with y hy
    rw [hF1 y hy]
  have hcont : ∀ y, a 1 < y → ContinuousAt (F 0) y ∧ ContinuousAt (F 1) y := by
    intro y hy
    have hy0 : y ≠ 0 := (ha1.trans hy).ne'
    have hev : ∀ᶠ t in 𝓝 y, a 1 < t := Ioi_mem_nhds hy
    have c0 : ContinuousAt G0 y := by simp only [hG0]; fun_prop (disch := assumption)
    have c1 : ContinuousAt G1 y := by simp only [hG1]; fun_prop (disch := assumption)
    exact ⟨c0.congr (hev.mono fun t ht => (hF0 t ht).symm),
      c1.congr (hev.mono fun t ht => (hF1 t ht).symm)⟩
  have hIci : ∀ j : Fin 2, ∀ y, a 1 < y →
      μ' (Ici y ×ˢ {j}) = ENNReal.ofReal (piStat m j - F j y) ∧ 0 ≤ piStat m j - F j y := by
    intro j y hy
    haveI := hfin j
    have hc : ContinuousAt (F j) y := by
      fin_cases j
      · exact (hcont y hy).1
      · exact (hcont y hy).2
    have h := ici_of_cdf (marg μ' j) (F j) (piStat m j)
      (fun y hy => by rw [marg_apply μ' j _ measurableSet_Iic]; exact hcdf y hy j)
      (fun y => (hmono j).2 _) (by fin_cases j; exacts [lim0, lim1]) y (ha1.trans hy) hc
    rw [marg_apply μ' j _ measurableSet_Ici] at h
    exact h
  have hsplit : ∀ y, {z : ℝ × Fin 2 | y ≤ z.1} = (Ici y ×ˢ {0}) ∪ (Ici y ×ˢ {1}) := by
    intro y; ext ⟨t, k⟩; fin_cases k <;> simp
  have hdisj : ∀ y : ℝ, Disjoint (Ici y ×ˢ ({0} : Set (Fin 2))) (Ici y ×ˢ ({1} : Set (Fin 2))) := fun y =>
    Set.disjoint_prod.2 (Or.inr (Set.disjoint_singleton.2 (by decide)))
  set K := B1 * (phi1i m θ1 - 1) * (a 1 ^ θ1)⁻¹ with hK
  set C := B2 * (phi1i m θ2 - 1) * (a 1 ^ θ2)⁻¹ with hC
  have hCpos : 0 < C :=
    mul_pos (mul_pos_of_neg_of_neg hB2 (by linarith)) (inv_pos.2 (Real.rpow_pos_of_pos ha1 θ2))
  refine ⟨C, hCpos, ?_⟩
  have h := ((tendsto_rpow_neg_atTop (sub_pos.2 hθ12)).const_mul K).add_const C
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (a 1)] with y hy
  have hy0 : 0 < y := ha1.trans hy
  obtain ⟨m0, n0⟩ := hIci 0 y hy
  obtain ⟨m1, n1⟩ := hIci 1 y hy
  rw [hsplit y, measure_union (hdisj y) (measurableSet_Ici.prod (measurableSet_singleton 1)), m0, m1,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal n0,
    ENNReal.toReal_ofReal n1, hF0 y hy, hF1 y hy]
  simp only [hG0, hG1, hK, hC]
  rw [exp_log_eq _ _ _ hy0 ha1, exp_log_eq _ _ _ hy0 ha1, show -(θ2 - θ1) = θ1 - θ2 by ring,
    Real.rpow_sub hy0]
  have hp2 := Real.rpow_pos_of_pos hy0 θ2
  field_simp
  ring

end MFIrrevTail

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha0 : 0 < a 0) (ha01 : a 0 < a 1)
    (θ1 θ2 : ℝ) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0) (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (A1 A2 B1 B2 : ℝ)
    (hsys : Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2)
    (hsys_unique : ∀ A1' A2' B1' B2' : ℝ,
      Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∀ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ →
      ∃ C : ℝ, 0 < C ∧
        Tendsto (fun y : ℝ => (μ {z | y ≤ z.1}).toReal / y ^ θ2) atTop (𝓝 C) :=
  MFIrrevTail.main m hδ hσ hp P S hS a ha0 ha01 θ1 θ2 hθ12 hθ2 hroot1 hroot2 A1 A2 B1 B2 hsys
    hsys_unique x hx i
