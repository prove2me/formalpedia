-- Prove2me | solution 1 for WinningLimitAverage.alphaWinningThresholdManyCandidates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:45:02.216169+00:00
-- url     : https://prove2.me/submissions/ec6a60c3-9fb7-4956-bec7-e3f58923f5a3

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold
import Theorems.hex_4e.hex_a6.Thm_WinningLimitAverage_icProb_eq_scoreProb
import Theorems.hex_6f.hex_6f.Thm_WinningLimitAverage_noCandidateTwoSupportersAgainstAll

namespace WinningLimitAverage
open MeasureTheory Filter Topology

instance isProbabilityMeasure_unifIcc : IsProbabilityMeasure unifIcc := by
  constructor; simp [unifIcc]

theorem unifIcc_Ioi {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ioi]
  have : Set.Ioi t ∩ Set.Icc 0 1 = Set.Ioc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Ioc]

theorem transpose_measurePreserving (n m : ℕ) :
    MeasurePreserving (fun s : ScoreMatrix n m => fun a v => s v a) (scoreMeasure n m)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) := by
  have h1 : scoreMeasure n m = (Measure.pi fun _ : Fin n × Fin m => unifIcc).map
      (MeasurableEquiv.curry (Fin n) (Fin m) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin m) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [scoreMeasure, ← this]
  have h2 : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) =
      (Measure.pi fun _ : Fin m × Fin n => unifIcc).map
      (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [← this]
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin n) (Fin m)))
      (Measure.pi fun _ : Fin n × Fin m => unifIcc)
      (Measure.pi fun _ : Fin m × Fin n => unifIcc) :=
    measurePreserving_piCongrLeft (fun _ => unifIcc) (Equiv.prodComm (Fin n) (Fin m))
  refine ⟨by fun_prop, ?_⟩
  rw [h1, h2, Measure.map_map (by fun_prop) (by fun_prop), ← h3.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Independence of the candidates' score columns. -/
theorem scoreMeasure_forall_columns (n m : ℕ) (E : Fin m → Set (Fin n → ℝ))
    (hE : ∀ a, MeasurableSet (E a)) :
    scoreMeasure n m {s | ∀ a, (fun v => s v a) ∈ E a} =
      ∏ a, (Measure.pi fun _ : Fin n => unifIcc) (E a) := by
  have hT := transpose_measurePreserving n m
  have : {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ E a} =
      (fun s : ScoreMatrix n m => fun a v => s v a) ⁻¹' (Set.univ.pi E) := by
    ext s; simp
  rw [this, hT.measure_preimage (MeasurableSet.univ_pi hE).nullMeasurableSet, Measure.pi_pi]

theorem measurableSet_of_lt_pattern {n : ℕ} (β : Fin n → ℝ) (Φ : (Fin n → Bool) → Prop) :
    MeasurableSet {x : Fin n → ℝ | Φ (fun v => decide (β v < x v))} := by
  have hf : Measurable (fun x : Fin n → ℝ => fun v => decide (β v < x v)) := by
    rw [measurable_pi_iff]
    intro v
    apply measurable_to_bool
    have h := measurableSet_lt (measurable_const (a := β v))
      (measurable_pi_apply (X := fun _ : Fin n => ℝ) v)
    convert h using 1
    ext x; simp
  exact hf (Set.to_countable _).measurableSet

theorem measurableSet_card_lt {n : ℕ} (β : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} := by
  have h := measurableSet_of_lt_pattern β
    (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
  have he : {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} =
      {x : Fin n → ℝ | (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
        (fun v => decide (β v < x v))} := by
    ext x; simp
  rw [he]; exact h

/-- `(∏ u)^{(n-1)/n} ≤ ∏_{v ≠ v₀} u_v` when `u_{v₀}` is the minimum of the nonnegative `u`. -/
theorem rpow_prod_le_prod_erase_min {n : ℕ} (u : Fin n → ℝ) (hu0 : ∀ v, 0 ≤ u v)
    (v0 : Fin n) (hv0 : ∀ v, u v0 ≤ u v) :
    (∏ v, u v) ^ (((n : ℝ) - 1) / n) ≤ ∏ v ∈ Finset.univ.erase v0, u v := by
  have hn : 0 < n := Fin.pos v0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ v, u v with hP
  set Q := ∏ v ∈ Finset.univ.erase v0, u v with hQ
  have hPQ : P = u v0 * Q := (Finset.mul_prod_erase _ _ (Finset.mem_univ v0)).symm
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun v _ => hu0 v
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun v _ => hu0 v
  rcases hP0.lt_or_eq with hPpos | hPzero
  · have hu0pos : 0 < u v0 := by
      rcases (hu0 v0).lt_or_eq with h | h
      · exact h
      · rw [hPQ, ← h, zero_mul] at hPpos; exact absurd hPpos (lt_irrefl 0)
    have hpow : u v0 ^ n ≤ P := by
      have : ∏ _v : Fin n, u v0 ≤ P :=
        Finset.prod_le_prod (fun v _ => hu0 v0) (fun v _ => hv0 v)
      simpa [Finset.prod_const] using this
    have hroot : u v0 ≤ P ^ ((1 : ℝ) / n) := by
      have h1 : u v0 = (u v0 ^ n) ^ ((1 : ℝ) / n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0pos.le]
        field_simp
        simp
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
    have hexp : ((n : ℝ) - 1) / n = 1 - 1 / n := by field_simp
    rw [hexp, Real.rpow_sub hPpos, Real.rpow_one]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hPpos _)]
    calc P = u v0 * Q := hPQ
      _ = Q * u v0 := mul_comm _ _
      _ ≤ Q * P ^ ((1 : ℝ) / n) := mul_le_mul_of_nonneg_left hroot hQ0
  · rw [← hPzero]
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · rw [Real.zero_rpow]
      · exact hQ0
      · have : (1 : ℝ) < n := by exact_mod_cast h2
        exact (div_pos (by linarith) hnR).ne'
    · have : n = 1 := by omega
      subst this
      have : Finset.univ.erase v0 = (∅ : Finset (Fin 1)) := by
        ext v; simp [Fin.fin_one_eq_zero v, Fin.fin_one_eq_zero v0]
      simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero]
      rw [hQ, this, Finset.prod_empty]

/-- `0 ≤ 2 ln m / m ≤ 1`. -/
theorem dsBase_nonneg (m : ℕ) : 0 ≤ dsBase m := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    have := Real.log_nonneg this
    positivity

theorem two_log_le (m : ℕ) : 2 * Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hm.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]

theorem dsBase_le_one (m : ℕ) : dsBase m ≤ 1 := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have hm : (0 : ℝ) < m := by exact_mod_cast h
    rw [div_le_one hm]; exact two_log_le m

theorem one_sub_dsBase_pow_le (m : ℕ) (hm : 0 < m) :
    (1 - dsBase m) ^ m ≤ 1 / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.one_sub_div_pow_le_exp_neg (n := m) (t := 2 * Real.log m) (two_log_le m)
  unfold dsBase
  refine this.trans (le_of_eq ?_)
  rw [Real.exp_neg, show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]

theorem dsLevel_mem (n m p : ℕ) : 0 ≤ dsLevel n m p ∧ dsLevel n m p ≤ 1 := by
  unfold dsLevel
  have h0 := dsBase_nonneg m
  have h1 := dsBase_le_one m
  have he : 0 ≤ ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2) := by positivity
  constructor
  · have := Real.rpow_le_one h0 h1 he; linarith
  · have := Real.rpow_nonneg h0 (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2))
    linarith

theorem unifIcc_Ici {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ici t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici t ∩ Set.Icc 0 1 = Set.Icc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

instance isProbabilityMeasure_scoreMeasure (n m : ℕ) : IsProbabilityMeasure (scoreMeasure n m) := by
  unfold scoreMeasure; infer_instance

theorem scoreProb_le_one (n m : ℕ) (A : Set (ScoreMatrix n m)) : scoreProb n m A ≤ 1 := by
  unfold scoreProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem scoreProb_nonneg (n m : ℕ) (A : Set (ScoreMatrix n m)) : 0 ≤ scoreProb n m A :=
  ENNReal.toReal_nonneg

/-- `Pr[A] ≥ 1 − Pr[Aᶜ]` for an arbitrary (not necessarily measurable) set. -/
theorem one_sub_compl_le_scoreProb (n m : ℕ) (A : Set (ScoreMatrix n m)) :
    1 - (scoreMeasure n m Aᶜ).toReal ≤ scoreProb n m A := by
  set μ := scoreMeasure n m
  have hsum : (1 : ENNReal) ≤ μ A + μ Aᶜ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have h1 : 1 ≤ (μ A).toReal + (μ Aᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  unfold scoreProb; linarith

/-- Squeeze: if `Pr[Aᶜ] ≤ b m` eventually and `b m → 0`, then `Pr[A] → 1`. -/
theorem tendsto_scoreProb_one_of_compl_le {n : ℕ} (A : ∀ m, Set (ScoreMatrix n m)) (b : ℕ → ℝ)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hle : ∀ᶠ m in Filter.atTop, (scoreMeasure n m (A m)ᶜ).toReal ≤ b m) :
    Filter.Tendsto (fun m => scoreProb n m (A m)) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun m => 1 - b m) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hle] with m hm
    linarith [one_sub_compl_le_scoreProb n m (A m)]
  · filter_upwards with m using scoreProb_le_one n m (A m)

theorem integrableOn_one_sub_rpow {θ : ℝ} (hθ1 : θ < 1) :
    IntegrableOn (fun y : ℝ => (1 - y) ^ (-θ)) (Set.Icc 0 1) := by
  have h : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-θ)) volume 0 1 := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -θ) (by linarith)
    have := h0.comp_sub_left 1
    simpa using this.symm
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
  exact h

theorem integral_one_sub_rpow {θ : ℝ} (hθ1 : θ < 1) :
    ∫ y, (1 - y) ^ (-θ) ∂unifIcc = 1 / (1 - θ) := by
  rw [unifIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun y => y ^ (-θ)) 1]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith))]
  have : -θ + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow this, show -θ + 1 = 1 - θ by ring]
  simp

/-- Tail bound for a product of independent uniforms: `Pr[∏ (1 - x_v) ≤ t] ≤ t^θ (1-θ)^{-n}`. -/
theorem prod_uniform_tail_le (n : ℕ) {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => unifIcc).real {x | ∏ v, (1 - x v) ≤ t} ≤
      t ^ θ * (1 / (1 - θ)) ^ n := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  set F : (Fin n → ℝ) → ℝ := fun x => ∏ v, (1 - x v) ^ (-θ)
  have hint : Integrable F ν := by
    apply Integrable.fintype_prod (f := fun _ y => (1 - y) ^ (-θ))
    intro i
    exact integrableOn_one_sub_rpow hθ1
  have hIF : ∫ x, F x ∂ν = (1 / (1 - θ)) ^ n := by
    simp only [F, ν]
    rw [integral_fintype_prod_eq_pow (fun y : ℝ => (1 - y) ^ (-θ)), integral_one_sub_rpow hθ1,
      Fintype.card_fin]
  have hae : ∀ᵐ x ∂ν, ∀ v, x v ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro v
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => unifIcc) v
    have h1 : ∀ᵐ y ∂unifIcc, y ∈ Set.Ico (0 : ℝ) 1 := by
      have hIcc : ∀ᵐ y ∂unifIcc, y ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have hne : ∀ᵐ y ∂unifIcc, y ≠ 1 := by
        rw [ae_iff]
        simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
        rw [unifIcc, Measure.restrict_apply (measurableSet_singleton 1)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [hIcc, hne] with y hy hy1
      exact ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
    exact hmp.quasiMeasurePreserving.ae h1
  have hF0 : 0 ≤ᵐ[ν] F := by
    filter_upwards [hae] with x hx
    exact Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by linarith [(hx v).2]) _
  have hmk := mul_meas_ge_le_integral_of_nonneg hF0 hint (t ^ (-θ))
  rw [hIF] at hmk
  have hsub : {x | ∏ v, (1 - x v) ≤ t} ≤ᵐ[ν] {x | t ^ (-θ) ≤ F x} := by
    filter_upwards [hae] with x hx
    show ∏ v, (1 - x v) ≤ t → t ^ (-θ) ≤ F x
    intro hxt
    have hpos : 0 < ∏ v, (1 - x v) := Finset.prod_pos fun v _ => by linarith [(hx v).2]
    have := Real.rpow_le_rpow_of_nonpos hpos hxt (by linarith : -θ ≤ 0)
    simp only [F]
    rw [← Real.finset_prod_rpow _ _ (fun v _ => by linarith [(hx v).2])] at this
    exact this
  have hmono : ν.real {x | ∏ v, (1 - x v) ≤ t} ≤ ν.real {x | t ^ (-θ) ≤ F x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have htθ : 0 < t ^ (-θ) := Real.rpow_pos_of_pos ht _
  have : ν.real {x | t ^ (-θ) ≤ F x} ≤ t ^ θ * (1 / (1 - θ)) ^ n := by
    have h2 : t ^ (-θ) = (t ^ θ)⁻¹ := Real.rpow_neg ht.le θ
    rw [h2] at hmk ⊢
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht θ)).1 hmk
  linarith

/-- `m · (c ln m / m)^{1+δ} → 0`. -/
theorem tendsto_mul_log_div_rpow (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => (m : ℝ) * (c * Real.log m / m) ^ (1 + δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (1 + δ) / x ^ δ) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_rpow_atTop (1 + δ) hδ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun m : ℕ => c ^ (1 + δ) * (Real.log m ^ (1 + δ) / (m : ℝ) ^ δ)) atTop
      (𝓝 (c ^ (1 + δ) * 0)) :=
    (h1.comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm'
  rw [Real.div_rpow (by positivity) hm0.le, Real.mul_rpow hc hlog, Real.rpow_add hm0,
    Real.rpow_one]
  field_simp

theorem scoreMeasure_column (n m : ℕ) (a : Fin m) (E : Set (Fin n → ℝ)) (hE : MeasurableSet E) :
    scoreMeasure n m {s | (fun v => s v a) ∈ E} = (Measure.pi fun _ : Fin n => unifIcc) E := by
  have h := scoreMeasure_forall_columns n m (fun b => if b = a then E else Set.univ)
    (fun b => by split_ifs <;> simp [hE])
  have hs : {s : ScoreMatrix n m | (fun v => s v a) ∈ E} =
      {s | ∀ b, (fun v => s v b) ∈ (if b = a then E else Set.univ)} := by
    ext s; simp only [Set.mem_setOf_eq]; constructor
    · intro h b; split_ifs with hb
      · subst hb; exact h
      · trivial
    · intro h; simpa using h a
  rw [hs, h]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem ae_scoreMeasure_mem_Icc (n m : ℕ) :
    ∀ᵐ s ∂(scoreMeasure n m), ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro v
  have hv := measurePreserving_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin m => unifIcc) v
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), ∀ a, x a ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro a
    have ha := measurePreserving_eval (μ := fun _ : Fin m => unifIcc) a
    exact ha.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  exact hv.quasiMeasurePreserving.ae h2


theorem dsBase_pos {m : ℕ} (hm : 2 ≤ m) : 0 < dsBase m := by
  unfold dsBase
  have : (1 : ℝ) < m := by exact_mod_cast hm
  have := Real.log_pos this
  positivity

theorem dsBase_lt_one {m : ℕ} (hm : 2 ≤ m) : dsBase m < 1 := by
  unfold dsBase
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [div_lt_one hm0]
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hs1 : Real.sqrt m ≠ 1 := by
    intro h
    have := Real.sq_sqrt hm0.le
    rw [h] at this; linarith
  have h1 : Real.log (Real.sqrt m) < Real.sqrt m - 1 := Real.log_lt_sub_one_of_pos hs hs1
  rw [Real.log_sqrt hm0.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]


theorem measurableSet_preimage_bool {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (f : X → ι → Bool) (hf : ∀ i, MeasurableSet {x | f x i = true}) (S : Set (ι → Bool)) :
    MeasurableSet (f ⁻¹' S) := by
  have : Measurable f := by
    rw [measurable_pi_iff]; intro i
    exact measurable_to_bool (hf i)
  exact this (Set.to_countable _).measurableSet

theorem DS_countable (n m : ℕ) : (DS n m).Countable := by
  have : DS n m ⊆ Set.range (fun p : Fin n → Fin (n ^ 2 + 1) => fun v => dsLevel n m (p v)) := by
    intro β hβ
    choose p hp1 hp2 hpv using hβ
    exact ⟨fun v => ⟨p v, by have := hp2 v; omega⟩, funext fun v => (hpv v).symm⟩
  exact (Set.countable_range _).mono this

theorem measurableSet_eventAD (n m : ℕ) : MeasurableSet (eventAD n m) := by
  have : eventAD n m = ⋂ a : Fin m, ⋃ β ∈ {β ∈ DS n m |
      dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n β},
      {s : ScoreMatrix n m | (Finset.univ.filter fun v => s v a < β v).card = n} := by
    ext s; simp [eventAD, and_assoc]
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.biUnion
    ((DS_countable n m).mono (fun β hβ => hβ.1)) fun β _ => ?_
  have := measurableSet_preimage_bool (fun (s : ScoreMatrix n m) (v : Fin n) => decide (s v a < β v))
    (fun v => by
      simpa using measurableSet_lt ((measurable_pi_apply (X := fun _ : Fin m => ℝ) a).comp
          (measurable_pi_apply (X := fun _ : Fin n => Fin m → ℝ) v))
        measurable_const)
    {c | (Finset.univ.filter fun v => c v = true).card = n}
  simpa using this

theorem measurableSet_eventAR (n m : ℕ) : MeasurableSet (eventAR n m) := by
  have : eventAR n m = ⋂ β ∈ DS n m, ({_s : ScoreMatrix n m | ¬ dsBase m < scoreSummary n β} ∪
      ⋃ a : Fin m, {s : ScoreMatrix n m |
        (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => β v < s v a).card : ℝ)}) := by
    ext s; simp [eventAR, or_iff_not_imp_left]
  rw [this]
  refine MeasurableSet.biInter (DS_countable n m) fun β _ => ?_
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun a => ?_)
  · by_cases h : dsBase m < scoreSummary n β <;> simp [h]
  · have := measurableSet_preimage_bool
      (fun (s : ScoreMatrix n m) (v : Fin n) => decide (β v < s v a))
      (fun v => by
        simpa using measurableSet_lt measurable_const
          ((measurable_pi_apply (X := fun _ : Fin m => ℝ) a).comp
          (measurable_pi_apply (X := fun _ : Fin n => Fin m → ℝ) v)))
      {c | (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => c v = true).card : ℝ)}
    simpa using this

end WinningLimitAverage

namespace WinningLimitAverage
open Filter Topology

theorem icProb_mono {n m : ℕ} {E F : Profile n m → Prop} (h : ∀ P, E P → F P) :
    icProb n m E ≤ icProb n m F := by
  classical
  unfold icProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun P hP => by simp at hP ⊢; exact h P hP

theorem icProb_nonneg {n m : ℕ} (E : Profile n m → Prop) : 0 ≤ icProb n m E := by
  unfold icProb; positivity

/-- Negative side of Theorem 3.1: an `α`-winning `k`-committee with `α > (k-1)/k` contains a
member preferred to every other candidate by at least two voters. -/
theorem winning_imp_twoSupporters {n m k : ℕ} (hk : 0 < k) (α : ℝ) (hnk : 2 * k ≤ n)
    (hα : 1 < ((α - ((k : ℝ) - 1) / k)) * n) (P : Profile n m) (S : Finset (Fin m))
    (hS : S.card = k) (hwin : IsAlphaWinning P α S) :
    ∃ a : Fin m, ∀ b : Fin m, b ≠ a → 2 ≤ (prefVoters P a b).card := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  -- each voter's favourite member of S
  let top : Fin n → Fin m := fun v => (S.exists_min_image (P v) hSne).choose
  have htopS : ∀ v, top v ∈ S := fun v => (S.exists_min_image (P v) hSne).choose_spec.1
  have htopmin : ∀ v, ∀ c ∈ S, P v (top v) ≤ P v c :=
    fun v => (S.exists_min_image (P v) hSne).choose_spec.2
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨c, hcS, hcfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := S) (f := top) (b := (n : ℝ) / k)
    (fun v _ => htopS v) hSne (by
      rw [hS, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; field_simp; rfl)
  set T := Finset.univ.filter fun v => top v = c
  refine ⟨c, fun b hbc => ?_⟩
  have hTsub : T ⊆ prefVoters P c b ∨ b ∉ S := by
    by_cases hb : b ∈ S
    · left
      intro v hv
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [prefVoters, Finset.mem_filter, Finset.mem_univ, true_and]
      have := htopmin v b hb
      rw [hv] at this
      exact lt_of_le_of_ne this (fun h => hbc ((P v).injective h).symm)
    · right; exact hb
  rcases hTsub with hT | hb
  · have h1 := Finset.card_le_card hT
    have h2 : (2 : ℝ) ≤ (n : ℝ) / k := by
      rw [le_div_iff₀ hkR]; exact_mod_cast (by omega : 2 * k ≤ n)
    have : (2 : ℝ) ≤ (prefVoters P c b).card := h2.trans (hcfib.trans (by exact_mod_cast h1))
    exact_mod_cast this
  · have hw := hwin b hb
    -- S ≻ b ⊆ (c ≻ b) ∪ Tᶜ
    have hsub : committeePrefVoters P S b ⊆ prefVoters P c b ∪ Finset.univ.filter
        (fun v => top v ≠ c) := by
      intro v hv
      simp only [committeePrefVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨c', hc'S, hc'⟩ := hv
      by_cases htv : top v = c
      · apply Finset.mem_union_left
        simp only [prefVoters, Finset.mem_filter, Finset.mem_univ, true_and]
        have := htopmin v c' hc'S
        rw [htv] at this
        exact lt_of_le_of_lt this hc'
      · apply Finset.mem_union_right; simp [htv]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcompl : (Finset.univ.filter fun v => top v ≠ c).card = n - T.card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun v => top v = c)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have e : (Finset.univ.filter fun v => top v ≠ c) =
          (Finset.univ.filter fun v => ¬ top v = c) := by
        ext v; simp
      rw [e]; simp only [T]; omega
    have hTn : T.card ≤ n := by
      simpa using Finset.card_le_univ T
    rw [hcompl] at hcard
    have hR : (α * n : ℝ) ≤ (prefVoters P c b).card + (n - T.card : ℝ) := by
      have : ((committeePrefVoters P S b).card : ℝ) ≤ ((prefVoters P c b).card + (n - T.card) : ℕ) :=
        by exact_mod_cast hcard
      push_cast [Nat.cast_sub hTn] at this
      linarith
    have hT' : (n : ℝ) / k ≤ T.card := hcfib
    have key : 1 < ((prefVoters P c b).card : ℝ) := by
      have e : (α - ((k : ℝ) - 1) / k) * n = α * n - n + (n : ℝ) / k := by field_simp; ring
      rw [e] at hα
      linarith
    have : 1 < (prefVoters P c b).card := by exact_mod_cast key
    omega

end WinningLimitAverage


namespace WinningLimitAverage
open MeasureTheory Filter Topology

/-- Score-model version of "some `k`-committee is `α`-winning". -/
def winningEventScore (α : ℝ) (k n m : ℕ) : Set (ScoreMatrix n m) :=
  {s | ∃ S : Finset (Fin m), S.card = k ∧
    ∀ a, a ∉ S → α * n ≤ ((Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card : ℝ)}

theorem winningProb_eq_score (α : ℝ) (k n m : ℕ) :
    winningProb α k n m = scoreProb n m (winningEventScore α k n m) := by
  apply icProb_eq_scoreProb
  intro s _ P hP
  have h : ∀ S a, committeePrefVoters P S a =
      Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c := by
    intro S a
    unfold committeePrefVoters
    exact Finset.filter_congr fun v _ => by simp only [hP]
  simp only [winningEventScore, Set.mem_setOf_eq, IsAlphaWinning, h]

theorem card_group_le (n D : ℕ) (hD : 0 < D) (i : ℕ) :
    (Finset.univ.filter fun v : Fin n => (v : ℕ) / D = i).card ≤ D := by
  have : (Finset.univ.filter fun v : Fin n => (v : ℕ) / D = i).card ≤
      (Finset.Ico (i * D) (i * D + D)).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_Ico, Set.mem_Ico]
      have h1 := Nat.div_add_mod (v : ℕ) D
      have h2 := Nat.mod_lt (v : ℕ) hD
      rw [hv] at h1
      rw [mul_comm] at h1
      generalize i * D = t at *
      constructor <;> omega
    · intro a _ b _ h; exact Fin.ext h
  simpa using this

/-- box of a voter set `G`: all coordinates in `G` are at least `1 - y` -/
def boxSet {n : ℕ} (G : Finset (Fin n)) (y : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun v => if v ∈ G then Set.Ici (1 - y) else Set.univ

theorem measurableSet_boxSet {n : ℕ} (G : Finset (Fin n)) (y : ℝ) :
    MeasurableSet (boxSet G y) :=
  MeasurableSet.univ_pi fun v => by split_ifs <;> simp [measurableSet_Ici]

theorem mem_boxSet {n : ℕ} (G : Finset (Fin n)) (y : ℝ) (x : Fin n → ℝ) :
    x ∈ boxSet G y ↔ ∀ v ∈ G, 1 - y ≤ x v := by
  simp only [boxSet, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h v hv; have := h v; simpa [hv] using this
  · intro h v; split_ifs with hv
    · exact h v hv
    · trivial

theorem pi_boxSet {n : ℕ} (G : Finset (Fin n)) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Measure.pi fun _ : Fin n => unifIcc) (boxSet G y) = ENNReal.ofReal (y ^ G.card) := by
  rw [boxSet, Measure.pi_pi]
  have : ∀ v, unifIcc (if v ∈ G then Set.Ici (1 - y) else Set.univ) =
      if v ∈ G then ENNReal.ofReal y else 1 := by
    intro v; split_ifs
    · rw [unifIcc_Ici (by linarith)]; congr 1; ring
    · simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ENNReal.ofReal_pow hy0]

/-- union of boxes over all `L`-subsets -/
def highSet (n L : ℕ) (y : ℝ) : Set (Fin n → ℝ) :=
  ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard L, boxSet T y

theorem measurableSet_highSet (n L : ℕ) (y : ℝ) : MeasurableSet (highSet n L y) :=
  Finset.measurableSet_biUnion _ fun T _ => measurableSet_boxSet T y

theorem mem_highSet_of_card {n L : ℕ} {y : ℝ} (x : Fin n → ℝ)
    (hx : L ≤ (Finset.univ.filter fun v => 1 - y ≤ x v).card) : x ∈ highSet n L y := by
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hx
  simp only [highSet, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop]
  refine ⟨T, ⟨Finset.subset_univ _, hTc⟩, ?_⟩
  rw [mem_boxSet]
  intro v hv
  have := hT hv; simpa using this

theorem pi_highSet_le (n L : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Measure.pi fun _ : Fin n => unifIcc) (highSet n L y) ≤
      (n.choose L : ENNReal) * ENNReal.ofReal (y ^ L) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hbox : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard L,
      (Measure.pi fun _ : Fin n => unifIcc) (boxSet T y) = ENNReal.ofReal (y ^ L) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [pi_boxSet T hy0 hy1, hT.2]
  rw [Finset.sum_congr rfl hbox, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]


theorem winningScore_compl_le (α : ℝ) (k n m L : ℕ) (hk : 0 < k) (hn : 0 < n) (hkm : k ≤ m)
    (hαL : α * n ≤ (n : ℝ) + 1 - L) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    scoreMeasure n m (winningEventScore α k n m)ᶜ ≤
      k * (1 - ENNReal.ofReal (y ^ ⌈(n : ℝ) / k⌉₊)) ^ m +
        m * ((n.choose L : ENNReal) * ENNReal.ofReal (y ^ L)) := by
  set D := ⌈(n : ℝ) / k⌉₊ with hDdef
  set ν := Measure.pi fun _ : Fin n => unifIcc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : 0 < D := Nat.ceil_pos.2 (by positivity)
  have hnD : n ≤ k * D := by
    have h1 : (n : ℝ) / k ≤ D := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ k * D := by rwa [div_le_iff₀ hkR, mul_comm] at h1
    exact_mod_cast h2
  have hgrp : ∀ v : Fin n, (v : ℕ) / D < k := by
    intro v
    rw [Nat.div_lt_iff_lt_mul hD]
    exact lt_of_lt_of_le v.isLt hnD
  set grp : Fin k → Finset (Fin n) := fun i => Finset.univ.filter fun v => (v : ℕ) / D = i
  set Fail : Fin k → Set (ScoreMatrix n m) :=
    fun i => {s | ∀ a, (fun v => s v a) ∈ (boxSet (grp i) y)ᶜ}
  set High : Fin m → Set (ScoreMatrix n m) :=
    fun a => {s | (fun v => s v a) ∈ highSet n L y}
  have hsub : (winningEventScore α k n m)ᶜ ⊆ (⋃ i, Fail i) ∪ ⋃ a, High a := by
    intro s hs
    by_contra hc
    apply hs
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hc
    obtain ⟨hF, hH⟩ := hc
    have hF' : ∀ i, ∃ a, (fun v => s v a) ∈ boxSet (grp i) y := by
      intro i; by_contra h; push_neg at h; exact hF i h
    choose c hc using hF'
    have hS0 : (Finset.univ.image c).card ≤ k := by
      refine (Finset.card_image_le).trans ?_; simp
    obtain ⟨S, hS0S, hSc⟩ := Finset.exists_superset_card_eq hS0 (by simpa using hkm)
    refine ⟨S, hSc, fun a _ => ?_⟩
    have hlow : (Finset.univ.filter fun v => 1 - y ≤ s v a).card < L := by
      by_contra h; push_neg at h
      exact hH a (mem_highSet_of_card _ h)
    have hsub2 : (Finset.univ.filter fun v => s v a < 1 - y) ⊆
        Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨c ⟨(v : ℕ) / D, hgrp v⟩, hS0S (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      have := (mem_boxSet _ _ _).1 (hc ⟨(v : ℕ) / D, hgrp v⟩) v (by simp [grp])
      linarith
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v => s v a < 1 - y)
    have e : (Finset.univ.filter fun v => ¬ s v a < 1 - y) =
        Finset.univ.filter fun v => 1 - y ≤ s v a := by
      ext v; simp
    rw [e, Finset.card_univ, Fintype.card_fin] at hsplit
    have hcard := Finset.card_le_card hsub2
    have h3 : (n : ℝ) + 1 - L ≤
        ((Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card : ℝ) := by
      have : n + 1 ≤ L + (Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card := by omega
      have : ((n + 1 : ℕ) : ℝ) ≤ ((L + (Finset.univ.filter fun v => ∃ c ∈ S, s v a < s v c).card
        : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    linarith
  have hFail : ∀ i, scoreMeasure n m (Fail i) ≤ (1 - ENNReal.ofReal (y ^ D)) ^ m := by
    intro i
    simp only [Fail]
    rw [scoreMeasure_forall_columns n m (fun _ => (boxSet (grp i) y)ᶜ)
      (fun _ => (measurableSet_boxSet _ _).compl), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prob_compl_eq_one_sub (measurableSet_boxSet _ _), pi_boxSet _ hy0 hy1]
    refine pow_le_pow_left₀ bot_le (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hy0 hy1 (card_group_le n D hD i))) _) m
  have hHigh : ∀ a, scoreMeasure n m (High a) ≤
      (n.choose L : ENNReal) * ENNReal.ofReal (y ^ L) := by
    intro a
    simp only [High]
    rw [scoreMeasure_column n m a _ (measurableSet_highSet n L y)]
    exact pi_highSet_le n L hy0 hy1
  calc scoreMeasure n m (winningEventScore α k n m)ᶜ
      ≤ scoreMeasure n m ((⋃ i, Fail i) ∪ ⋃ a, High a) := measure_mono hsub
    _ ≤ scoreMeasure n m (⋃ i, Fail i) + scoreMeasure n m (⋃ a, High a) := measure_union_le _ _
    _ ≤ (∑ i, scoreMeasure n m (Fail i)) + ∑ a, scoreMeasure n m (High a) :=
        add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (∑ _i : Fin k, (1 - ENNReal.ofReal (y ^ D)) ^ m) +
          ∑ _a : Fin m, (n.choose L : ENNReal) * ENNReal.ofReal (y ^ L) :=
        add_le_add (Finset.sum_le_sum fun i _ => hFail i) (Finset.sum_le_sum fun a _ => hHigh a)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]


theorem winningScore_tendsto_one (α : ℝ) (k n L : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hαL : α * n ≤ (n : ℝ) + 1 - L) (hDL : ⌈(n : ℝ) / k⌉₊ + 1 ≤ L) :
    Tendsto (fun m => winningProb α k n m) atTop (𝓝 1) := by
  set D := ⌈(n : ℝ) / k⌉₊ with hDdef
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hD : 0 < D := Nat.ceil_pos.2 (by positivity)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  simp_rw [winningProb_eq_score]
  set b : ℕ → ℝ := fun m => k * (1 / (m : ℝ) ^ 2) +
    (n.choose L : ℝ) * ((m : ℝ) * (2 * Real.log m / m) ^ (1 + 1 / (D : ℝ)))
  refine tendsto_scoreProb_one_of_compl_le _ b ?_ ?_
  · have h1 : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa [one_div_pow] using this
    have h2 := tendsto_mul_log_div_rpow 2 (1 / (D : ℝ)) (by norm_num) (by positivity)
    have := (h1.const_mul (k : ℝ)).add (h2.const_mul (n.choose L : ℝ))
    simpa [b] using this
  · filter_upwards [eventually_ge_atTop (max k 2)] with m hm
    have hkm : k ≤ m := le_of_max_le_left hm
    have hm2 : 2 ≤ m := le_of_max_le_right hm
    set x := dsBase m
    have hx0 : 0 < x := dsBase_pos hm2
    have hx1 : x ≤ 1 := dsBase_le_one m
    set y := x ^ (1 / (D : ℝ))
    have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
    have hy1 : y ≤ 1 := Real.rpow_le_one hx0.le hx1 (by positivity)
    have hyD : y ^ D = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_cancel hDR.ne', Real.rpow_one]
    have hyL : y ^ L ≤ x ^ (1 + 1 / (D : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
      have : ((D : ℝ) + 1) ≤ L := by exact_mod_cast hDL
      rw [one_add_div hDR.ne', div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right this hDR.le
    have hmain := winningScore_compl_le α k n m L hk hn hkm hαL hy0 hy1
    rw [← hDdef, hyD] at hmain
    have hmR : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hfirst : (1 - ENNReal.ofReal x) ^ m = ENNReal.ofReal ((1 - x) ^ m) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0.le,
        ENNReal.ofReal_pow (by linarith)]
    have hb0 : 0 ≤ b m := by simp only [b]; positivity
    apply ENNReal.toReal_le_of_le_ofReal hb0
    refine hmain.trans ?_
    simp only [b]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), hfirst]
    gcongr
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      gcongr
      exact one_sub_dsBase_pow_le m (by omega)
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_left_comm]
      gcongr
      exact hyL
end WinningLimitAverage


namespace WinningLimitAverage
open Filter Topology

theorem alphaWinningThreshold_aux (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (α < ((k : ℝ) - 1) / k → Tendsto (fun m : ℕ => winningProb α k n m) atTop (𝓝 1)) ∧
      (((k : ℝ) - 1) / k < α → Tendsto (fun m : ℕ => winningProb α k n m) atTop (𝓝 0)) := by
  set ε := ((k : ℝ) - 1) / k - α with hε
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨2 * k + ⌈2 / |ε|⌉₊, fun n hn => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
  · have hεpos : 0 < ε := by rw [hε]; linarith
    have hnR : (⌈2 / |ε|⌉₊ : ℝ) < n := by
      have : ⌈2 / |ε|⌉₊ < n := by omega
      exact_mod_cast this
    have hεn : 2 < ε * n := by
      have h1 : 2 / ε < n := lt_of_le_of_lt (by rw [abs_of_pos hεpos]; exact Nat.le_ceil _) hnR
      rw [div_lt_iff₀ hεpos] at h1; linarith
    have hn0 : 0 < n := by omega
    have hnR0 : (0 : ℝ) < n := by exact_mod_cast hn0
    have hk1 : ((k : ℝ) - 1) / k = 1 - 1 / k := by field_simp
    have h1α : 0 ≤ (1 - α) * n := by
      have : α < 1 := by
        have : ((k : ℝ) - 1) / k < 1 := by rw [hk1]; have := one_div_pos.2 hkR; linarith
        linarith
      nlinarith
    refine winningScore_tendsto_one α k n (⌊(1 - α) * n⌋₊ + 1) hk hn0 ?_ ?_
    · have := Nat.floor_le h1α
      push_cast; nlinarith
    · have hc : (⌈(n : ℝ) / k⌉₊ : ℝ) < n / k + 1 := Nat.ceil_lt_add_one (by positivity)
      have : ⌈(n : ℝ) / k⌉₊ ≤ ⌊(1 - α) * n⌋₊ := by
        apply Nat.le_floor
        have e : (1 - α) * n = n / k + ε * n := by
          rw [hε, hk1]; field_simp; ring
        rw [e]; linarith
      omega
  · have hεneg : ε < 0 := by rw [hε]; linarith
    have hnR : (⌈2 / |ε|⌉₊ : ℝ) < n := by
      have : ⌈2 / |ε|⌉₊ < n := by omega
      exact_mod_cast this
    have hεn : 2 < -ε * n := by
      have hpos : 0 < -ε := by linarith
      have h1 : 2 / -ε < n := lt_of_le_of_lt (by rw [abs_of_neg hεneg]; exact Nat.le_ceil _) hnR
      rw [div_lt_iff₀ hpos] at h1; linarith
    have hnk : 2 * k ≤ n := by omega
    have hα' : 1 < (α - ((k : ℝ) - 1) / k) * n := by
      have : α - ((k : ℝ) - 1) / k = -ε := by rw [hε]; ring
      rw [this]; linarith
    have hn0 : 0 < n := by omega
    have hlim := noCandidateTwoSupportersAgainstAll n hn0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun m => icProb_nonneg _) (fun m => ?_)
    unfold winningProb
    apply icProb_mono
    rintro P ⟨S, hS, hwin⟩
    exact winning_imp_twoSupporters hk α hnk hα' P S hS hwin

end WinningLimitAverage

theorem solution (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (α < ((k : ℝ) - 1) / k → Filter.Tendsto (fun m : ℕ => WinningLimitAverage.winningProb α k n m)
        Filter.atTop (nhds 1)) ∧
      (((k : ℝ) - 1) / k < α → Filter.Tendsto (fun m : ℕ => WinningLimitAverage.winningProb α k n m)
        Filter.atTop (nhds 0)) :=
  WinningLimitAverage.alphaWinningThreshold_aux k hk α hα0 hα1
