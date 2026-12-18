-- Prove2me | solution 1 for WinningLimitAverage.alphaDominatingThresholdManyCandidates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:02:33.930057+00:00
-- url     : https://prove2.me/submissions/2a93c694-2252-4504-976b-ba6462209667

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold
import Theorems.hex_4e.hex_a6.Thm_WinningLimitAverage_icProb_eq_scoreProb
import Theorems.hex_08.hex_f5.Thm_WinningLimitAverage_discretizationEventLimit
import Theorems.hex_71.hex_86.Thm_WinningLimitAverage_realCandidateBeatsDiscreteVector
import Theorems.hex_e5.hex_53.Thm_WinningLimitAverage_mixedDiscreteVectorDominates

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
open MeasureTheory Filter Topology

theorem card_voterGroup_le (n k : ℕ) (i : Fin k) :
    (voterGroup n k i).card ≤ ⌈(n : ℝ) / k⌉₊ := by
  set A := ⌈(i : ℝ) * n / k⌉₊
  set B := ⌈((i : ℝ) + 1) * n / k⌉₊
  have h1 : (voterGroup n k i).card ≤ (Finset.Ico A B).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
    · intro v hv
      simp only [voterGroup, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
      simpa [A, B] using hv
    · intro a _ b _ h; exact Fin.ext h
  have h2 : B ≤ A + ⌈(n : ℝ) / k⌉₊ := by
    have : ((i : ℝ) + 1) * n / k = (i : ℝ) * n / k + (n : ℝ) / k := by ring
    simp only [B, A, this]
    exact Nat.ceil_add_le _ _
  rw [Nat.card_Ico] at h1
  omega

theorem cyclic_index_eq (k : ℕ) (i j : Fin k) :
    (((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat = ((i - j : Fin k) : ℕ) := by
  have hk : 0 < k := Fin.pos i
  rw [Fin.coe_sub]
  have hj := j.isLt
  have : ((i : ℤ) - (j : ℤ)) = (((i : ℕ) + (k - (j : ℕ)) : ℕ) : ℤ) + (-1) * (k : ℤ) := by
    push_cast [Nat.cast_sub hj.le]; ring
  rw [this, Int.add_mul_emod_self_right, ← Int.natCast_mod, Int.toNat_natCast]
  congr 1; omega

theorem sum_fin_sub (k : ℕ) : ∑ i : Fin k, ((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) =
    (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hs : ∑ i : Fin k, ((i : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) k]
    have := Finset.sum_range_id_mul_two k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    have h' : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub h]; simp
    push_cast at h'
    linarith
  have : ∑ i : Fin k, ((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) =
      ∑ i : Fin k, ((k : ℝ) - 1) - ∑ i : Fin k, ((i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; push_cast; ring
  rw [this, hs]; simp; ring

/-- `∏_{l=1}^k (1 − θ_l)^{⌈n/k⌉} = r/m`. -/
theorem prod_one_sub_theta (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hm : 0 < m) :
    ∏ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^ ⌈(n : ℝ) / k⌉₊ = r / m := by
  set d := ⌈(n : ℝ) / k⌉₊
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < d := by
    have : 0 < (n : ℝ) / k := by positivity
    exact_mod_cast Nat.ceil_pos.2 this
  set L := Real.log r - Real.log m
  have hterm : ∀ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^ d =
      Real.exp (((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) * (2 * L / ((k : ℝ) * ((k : ℝ) - 1)))) := by
    intro i
    simp only [cyclicTheta, sub_sub_cancel]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun i _ => hterm i), ← Real.exp_sum, ← Finset.sum_mul, sum_fin_sub]
  have : (k : ℝ) * ((k : ℝ) - 1) / 2 * (2 * L / ((k : ℝ) * ((k : ℝ) - 1))) = L := by
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    field_simp
  rw [this, Real.exp_sub, Real.exp_log hr, Real.exp_log (by exact_mod_cast hm)]

theorem cyclicTheta_mem (n m k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r) (hrm : r < m) (l : ℕ)
    (hl : l ≤ k) : 0 ≤ cyclicTheta n m k r l ∧ cyclicTheta n m k r l ≤ 1 := by
  unfold cyclicTheta
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlR : (l : ℝ) ≤ k := by exact_mod_cast hl
  have hL : Real.log r - Real.log m ≤ 0 := by
    have := Real.log_lt_log hr hrm; linarith
  have h1 : 0 ≤ ((k : ℝ) - l) / ((k : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have h2 : 2 * (Real.log r - Real.log m) / n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have h3 : 0 ≤ ((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ) := by positivity
  have hneg : ((k : ℝ) - l) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
      (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
  constructor
  · have := Real.exp_le_one_iff.2 hneg; linarith
  · have := Real.exp_pos (((k : ℝ) - l) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
      (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ))); linarith

/-- The column event "candidate `a` can serve as `c_j`". -/
def colGood (n m k : ℕ) (r : ℝ) (j : Fin k) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin k, ∀ v ∈ voterGroup n k i,
    cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ x v}

theorem measurableSet_colGood (n m k : ℕ) (r : ℝ) (j : Fin k) :
    MeasurableSet (colGood n m k r j) := by
  have : colGood n m k r j = ⋂ i : Fin k, ⋂ v ∈ voterGroup n k i,
      {x : Fin n → ℝ | cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ x v} := by
    ext x; simp [colGood]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.biInter (Finset.countable_toSet _) fun v _ => ?_
  exact measurableSet_le measurable_const (measurable_pi_apply v)

theorem colGood_prob_ge (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrm : r < m) (j : Fin k) :
    ENNReal.ofReal (r / m) ≤ (Measure.pi fun _ : Fin n => unifIcc) (colGood n m k r j) := by
  have hm : 0 < m := by
    have : (0 : ℝ) < m := hr.trans hrm
    exact_mod_cast this
  have : NeZero k := ⟨by omega⟩
  set θ : Fin k → ℝ := fun i => cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1)
  have hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := by
    intro i
    apply cyclicTheta_mem n m k hk r hr hrm
    rw [cyclic_index_eq]; have := (i - j).isLt; omega
  set t : Fin n → ℝ := fun v => 1 - ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i),
    (1 - θ i)
  have hprod01 : ∀ v, 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i) ∧
      ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i) ≤ 1 := by
    intro v
    exact ⟨Finset.prod_nonneg fun i _ => by linarith [(hθ i).2],
      Finset.prod_le_one (fun i _ => by linarith [(hθ i).2]) (fun i _ => by linarith [(hθ i).1])⟩
  set Bx := Set.univ.pi fun v => Set.Ici (t v)
  have hsub : Bx ⊆ colGood n m k r j := by
    intro x hx i v hv
    simp only [Bx, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies] at hx
    have hle : ∏ i' ∈ Finset.univ.filter (fun i' => v ∈ voterGroup n k i'), (1 - θ i') ≤
        1 - θ i := by
      have hi : i ∈ Finset.univ.filter (fun i' => v ∈ voterGroup n k i') := by simp [hv]
      rw [← Finset.mul_prod_erase _ _ hi]
      have : ∏ i' ∈ (Finset.univ.filter (fun i' => v ∈ voterGroup n k i')).erase i,
          (1 - θ i') ≤ 1 :=
        Finset.prod_le_one (fun i _ => by linarith [(hθ i).2]) (fun i _ => by linarith [(hθ i).1])
      have h0 : 0 ≤ 1 - θ i := by linarith [(hθ i).2]
      nlinarith
    have := hx v
    show θ i ≤ x v
    simp only [t] at this
    linarith
  have hBx : (Measure.pi fun _ : Fin n => unifIcc) Bx =
      ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ (voterGroup n k i).card) := by
    rw [Measure.pi_pi]
    have : ∀ v, unifIcc (Set.Ici (t v)) =
        ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i)) := by
      intro v
      rw [unifIcc_Ici (by simp only [t]; linarith [(hprod01 v).2])]
      simp [t]
    simp_rw [this]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (hprod01 v).1)]
    congr 1
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun i => voterGroup n k i)]
    · simp [Finset.prod_const]
    · intro v i; simp
  calc ENNReal.ofReal (r / m)
      = ENNReal.ofReal (∏ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^
          ⌈(n : ℝ) / k⌉₊) := by rw [prod_one_sub_theta n m k hn hk r hr hm]
    _ = ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ ⌈(n : ℝ) / k⌉₊) := by
        congr 1
        refine (Fintype.prod_equiv (Equiv.addRight j) _ _ ?_)
        intro i
        simp only [θ, Equiv.coe_addRight, cyclic_index_eq, add_sub_cancel_right]
    _ ≤ ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ (voterGroup n k i).card) := by
        apply ENNReal.ofReal_le_ofReal
        apply Finset.prod_le_prod
        · intro i _; exact pow_nonneg (by linarith [(hθ i).2]) _
        · intro i _
          exact pow_le_pow_of_le_one (by linarith [(hθ i).2]) (by linarith [(hθ i).1])
            (card_voterGroup_le n k i)
    _ = _ := hBx.symm
    _ ≤ _ := measure_mono hsub

theorem cyclic_compl_le (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrm : r < m) :
    (scoreMeasure n m {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ).toReal
      ≤ k * Real.exp (-r) := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  have hsub : {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ ⊆
      ⋃ j : Fin k, {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} := by
    intro s hs
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, Set.mem_compl_iff, not_forall,
      not_not] at hcon
    choose c hc using hcon
    exact hs ⟨c, fun i j v hv => hc j i v hv⟩
  have hj : ∀ j : Fin k, scoreMeasure n m {s : ScoreMatrix n m |
      ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} ≤ ENNReal.ofReal (Real.exp (-r)) := by
    intro j
    rw [scoreMeasure_forall_columns n m (fun _ => (colGood n m k r j)ᶜ)
      (fun _ => (measurableSet_colGood n m k r j).compl), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prob_compl_eq_one_sub (measurableSet_colGood n m k r j)]
    have hg := colGood_prob_ge n m k hn hk r hr hrm j
    have hm : (0 : ℝ) < m := hr.trans hrm
    calc (1 - ν (colGood n m k r j)) ^ m ≤ (1 - ENNReal.ofReal (r / m)) ^ m := by
          gcongr
      _ = ENNReal.ofReal ((1 - r / m) ^ m) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
            ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one hm]; exact hrm.le)]
      _ ≤ ENNReal.ofReal (Real.exp (-r)) :=
          ENNReal.ofReal_le_ofReal (Real.one_sub_div_pow_le_exp_neg hrm.le)
  have : scoreMeasure n m {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ ≤
      k * ENNReal.ofReal (Real.exp (-r)) := by
    calc _ ≤ scoreMeasure n m (⋃ j : Fin k, {s : ScoreMatrix n m |
          ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ}) := measure_mono hsub
      _ ≤ ∑ j : Fin k, scoreMeasure n m {s : ScoreMatrix n m |
          ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin k, ENNReal.ofReal (Real.exp (-r)) := Finset.sum_le_sum fun j _ => hj j
      _ = k * ENNReal.ofReal (Real.exp (-r)) := by simp
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_natCast]
    at h2

theorem cyclicThresholdCommitteeExists_aux (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℕ → ℝ)
    (hr_lt : ∀ m : ℕ, r m < m) (hr : Tendsto r atTop atTop) :
    Tendsto (fun m : ℕ => scoreProb n m
      {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k (r m) s c}) atTop (𝓝 1) := by
  apply tendsto_scoreProb_one_of_compl_le _ (fun m => k * Real.exp (-r m))
  · have : Tendsto (fun m => Real.exp (-r m)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hr
    simpa using this.const_mul (k : ℝ)
  · filter_upwards [hr.eventually_gt_atTop 0] with m hm
    exact cyclic_compl_le n m k hn hk (r m) hm (hr_lt m)

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

/-- Score-model version of "some `k`-committee is `α`-dominating". -/
def domEventScore (α : ℝ) (k n m : ℕ) : Set (ScoreMatrix n m) :=
  {s | ∃ S : Finset (Fin m), S.card = k ∧ ∀ a, a ∉ S → ∃ b ∈ S,
    α * n ≤ ((Finset.univ.filter fun v => s v a < s v b).card : ℝ)}

theorem dominatingProb_eq_score (α : ℝ) (k n m : ℕ) :
    dominatingProb α k n m = scoreProb n m (domEventScore α k n m) := by
  apply icProb_eq_scoreProb
  intro s _ P hP
  have h : ∀ b a, prefVoters P b a = Finset.univ.filter fun v => s v a < s v b := by
    intro b a
    unfold prefVoters
    exact Finset.filter_congr fun v _ => by simp only [hP]
  simp only [domEventScore, Set.mem_setOf_eq, IsAlphaDominating, h]

theorem exists_voterGroup (n k : ℕ) (hk : 0 < k) (v : Fin n) : ∃ i : Fin k, v ∈ voterGroup n k i := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hex : ∃ i : ℕ, (v : ℕ) < ⌈((i : ℝ) + 1) * n / k⌉₊ := by
    refine ⟨k - 1, ?_⟩
    have : (((k - 1 : ℕ) : ℝ) + 1) * n / k = n := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [this, Nat.ceil_natCast]; exact v.isLt
  classical
  set i0 := Nat.find hex
  have hi0 : (v : ℕ) < ⌈((i0 : ℝ) + 1) * n / k⌉₊ := Nat.find_spec hex
  have hi0k : i0 < k := by
    have : i0 ≤ k - 1 := Nat.find_min' hex (by
      have : (((k - 1 : ℕ) : ℝ) + 1) * n / k = n := by
        rw [Nat.cast_sub (by omega)]; field_simp; ring
      rw [this, Nat.ceil_natCast]; exact v.isLt)
    omega
  refine ⟨⟨i0, hi0k⟩, ?_⟩
  simp only [voterGroup, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, hi0⟩
  rcases Nat.eq_zero_or_pos i0 with h0 | hpos
  · simp [h0]
  · obtain ⟨j, hj⟩ : ∃ j, i0 = j + 1 := ⟨i0 - 1, by omega⟩
    have hmin := Nat.find_min hex (show j < i0 by omega)
    push_neg at hmin
    have e : ((i0 : ℝ)) * n / k = ((j : ℝ) + 1) * n / k := by rw [hj]; push_cast; ring
    rw [e]; exact hmin

/-- the number of thresholds `θ_{t+1}`, `t ∈ [k]`, strictly above `x_v`, summed over voters -/
noncomputable def cntCol (n m k : ℕ) (r : ℝ) (x : Fin n → ℝ) : ℕ :=
  ∑ v, (Finset.univ.filter fun t : Fin k => x v < cyclicTheta n m k r ((t : ℕ) + 1)).card

theorem exists_dominator {n m k : ℕ} (hk : 0 < k) (r α : ℝ) (s : ScoreMatrix n m)
    (c : Fin k → Fin m) (hc : IsCyclicThresholdCommittee n m k r s c) (a : Fin m)
    (hcnt : (k : ℝ) * (α * n) ≤ cntCol n m k r (fun v => s v a)) :
    ∃ j, α * n ≤ ((Finset.univ.filter fun v => s v a < s v (c j)).card : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  by_contra h
  push_neg at h
  have hsum : (∑ j : Fin k, ((Finset.univ.filter fun v => s v a < s v (c j)).card : ℝ)) <
      ∑ _j : Fin k, α * n := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : cntCol n m k r (fun v => s v a) ≤
      ∑ j : Fin k, (Finset.univ.filter fun v => s v a < s v (c j)).card := by
    have hswap : ∑ j : Fin k, (Finset.univ.filter fun v => s v a < s v (c j)).card =
        ∑ v : Fin n, (Finset.univ.filter fun j : Fin k => s v a < s v (c j)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    unfold cntCol
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨i, hi⟩ := exists_voterGroup n k hk v
    have hcard : (Finset.univ.filter fun t : Fin k => s v a < cyclicTheta n m k r ((t : ℕ) + 1)).card
        = (Finset.univ.filter fun j : Fin k =>
            s v a < cyclicTheta n m k r (((i - j : Fin k) : ℕ) + 1)).card := by
      apply Finset.card_nbij' (fun t => i - t) (fun j => i - j)
      · intro t ht; simpa using ht
      · intro j hj; simpa using hj
      · intro t _; simp
      · intro j _; simp
    rw [hcard]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := hc i j v hi
    rw [cyclic_index_eq] at this
    linarith
  have : ((cntCol n m k r (fun v => s v a) : ℕ) : ℝ) ≤
      ∑ j : Fin k, ((Finset.univ.filter fun v => s v a < s v (c j)).card : ℝ) := by
    exact_mod_cast hle
  linarith


theorem cyclicTheta_last (n m k : ℕ) (r : ℝ) : cyclicTheta n m k r k = 0 := by
  simp [cyclicTheta]

/-- the common factor `c = 2 (ln r − ln m)/n · (n/k)/⌈n/k⌉ ≤ 0` -/
noncomputable def cycC (n m k : ℕ) (r : ℝ) : ℝ :=
  (2 * (Real.log r - Real.log m) / n) * (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ))

theorem one_sub_cyclicTheta (n m k : ℕ) (r : ℝ) (i : ℕ) :
    1 - cyclicTheta n m k r i = Real.exp (((k : ℝ) - i) / ((k : ℝ) - 1) * cycC n m k r) := by
  simp only [cyclicTheta, cycC]; ring_nf

theorem cycC_nonpos (n m k : ℕ) {r : ℝ} (hr : 0 < r) (hrm : r < m) : cycC n m k r ≤ 0 := by
  unfold cycC
  have : Real.log r - Real.log m < 0 := by
    have := Real.log_lt_log hr hrm; linarith
  apply mul_nonpos_of_nonpos_of_nonneg
  · apply div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  · positivity

theorem cyclicTheta_anti (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m)
    {t t' : ℕ} (h : t ≤ t') : cyclicTheta n m k r (t' + 1) ≤ cyclicTheta n m k r (t + 1) := by
  have h1 := one_sub_cyclicTheta n m k r (t + 1)
  have h2 := one_sub_cyclicTheta n m k r (t' + 1)
  have hc := cycC_nonpos n m k hr hrm
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have : ((k : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - 1) * cycC n m k r ≤
      ((k : ℝ) - ((t' + 1 : ℕ) : ℝ)) / ((k : ℝ) - 1) * cycC n m k r := by
    apply mul_le_mul_of_nonpos_right _ hc
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : ((t : ℕ) : ℝ) ≤ t' := by exact_mod_cast h
    push_cast; linarith
  have := Real.exp_le_exp.2 this
  linarith

/-- band index of a score: the number of thresholds above it -/
theorem band_spec (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m) {z : ℝ}
    (hz : 0 ≤ z) :
    (Finset.univ.filter fun t : Fin k => z < cyclicTheta n m k r ((t : ℕ) + 1)).card < k ∧
    cyclicTheta n m k r
      ((Finset.univ.filter fun t : Fin k => z < cyclicTheta n m k r ((t : ℕ) + 1)).card + 1) ≤ z := by
  set F := Finset.univ.filter fun t : Fin k => z < cyclicTheta n m k r ((t : ℕ) + 1)
  have hlast : (⟨k - 1, by omega⟩ : Fin k) ∉ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have : k - 1 + 1 = k := by omega
    simp only [this, cyclicTheta_last]; exact hz
  have hlt : F.card < k := by
    have : F ⊆ Finset.univ.erase ⟨k - 1, by omega⟩ := by
      intro t ht; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact hlast ht
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨hlt, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.Iic (⟨F.card, hlt⟩ : Fin k) ⊆ F := by
    intro t ht
    simp only [Finset.mem_Iic] at ht
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    have := cyclicTheta_anti n m k hk hr hrm (t := (t : ℕ)) (t' := F.card) (by
      rw [Fin.le_def] at ht; simpa using ht)
    linarith
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  simp at this

/-- the box of a band assignment `g` -/
def bandBox (n m k : ℕ) (r : ℝ) (g : Fin n → Fin k) : Set (Fin n → ℝ) :=
  Set.univ.pi fun v => Set.Ici (cyclicTheta n m k r ((g v : ℕ) + 1))

theorem pi_bandBox (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m) (g : Fin n → Fin k) :
    (Measure.pi fun _ : Fin n => unifIcc) (bandBox n m k r g) =
      ENNReal.ofReal (Real.exp (cycC n m k r / ((k : ℝ) - 1) *
        ∑ v, ((k : ℝ) - 1 - (g v : ℝ)))) := by
  rw [bandBox, Measure.pi_pi]
  have hθ : ∀ v, unifIcc (Set.Ici (cyclicTheta n m k r ((g v : ℕ) + 1))) =
      ENNReal.ofReal (Real.exp (cycC n m k r / ((k : ℝ) - 1) * ((k : ℝ) - 1 - (g v : ℝ)))) := by
    intro v
    rw [unifIcc_Ici (cyclicTheta_mem n m k hk r hr hrm _ (by omega)).1, one_sub_cyclicTheta]
    congr 2; push_cast; ring
  simp_rw [hθ]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.mul_sum]

theorem bandBox_le (n m k : ℕ) (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hrm : r < m) (α : ℝ)
    (g : Fin n → Fin k) (hg : (∑ v, (g v : ℝ)) < k * (α * n)) :
    (Measure.pi fun _ : Fin n => unifIcc) (bandBox n m k r g) ≤
      ENNReal.ofReal (Real.exp (cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)))) := by
  rw [pi_bandBox n m k hk hr hrm g]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hc : cycC n m k r / ((k : ℝ) - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (cycC_nonpos n m k hr hrm) (by linarith)
  apply mul_le_mul_of_nonpos_left _ hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith


theorem domScore_compl_le (α : ℝ) (k n m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (hrm : r < m) :
    (scoreMeasure n m (domEventScore α k n m)ᶜ).toReal ≤
      k * Real.exp (-r) + m * ((k : ℝ) ^ n *
        Real.exp (cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)))) := by
  classical
  set E := Real.exp (cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)))
  set μ := scoreMeasure n m
  set ν := Measure.pi fun _ : Fin n => unifIcc
  set G := Finset.univ.filter fun g : Fin n → Fin k => (∑ v, (g v : ℝ)) < k * (α * n)
  set U := ⋃ g ∈ G, bandBox n m k r g
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun g _ =>
    MeasurableSet.univ_pi fun v => measurableSet_Ici
  set Cyc := {s : ScoreMatrix n m | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}
  set High : Fin m → Set (ScoreMatrix n m) := fun a => {s | (fun v => s v a) ∈ U}
  set Null := {s : ScoreMatrix n m | ¬ ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1}
  have hsub : (domEventScore α k n m)ᶜ ⊆ Cycᶜ ∪ (⋃ a, High a) ∪ Null := by
    intro s hs
    by_contra hc
    apply hs
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_or, not_not,
      not_exists] at hc
    obtain ⟨⟨⟨c, hcyc⟩, hH⟩, hN⟩ := hc
    have hN' : ∀ v a, s v a ∈ Set.Icc (0 : ℝ) 1 := by simpa [Null] using hN
    have hS0 : (Finset.univ.image c).card ≤ k := by
      refine (Finset.card_image_le).trans ?_; simp
    obtain ⟨S, hS0S, hSc⟩ := Finset.exists_superset_card_eq hS0 (by simpa using hkm)
    refine ⟨S, hSc, fun a _ => ?_⟩
    have hcnt : (k : ℝ) * (α * n) ≤ cntCol n m k r (fun v => s v a) := by
      by_contra hlt
      push_neg at hlt
      apply hH a
      have hb := fun v => band_spec n m k hk hr hrm (hN' v a).1
      let g : Fin n → Fin k := fun v => ⟨_, (hb v).1⟩
      have hgG : g ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (∑ v, (g v : ℝ)) = (cntCol n m k r (fun v => s v a) : ℝ) := by
          simp only [cntCol, g]; push_cast; rfl
        rw [this]; exact hlt
      simp only [High, U, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      refine ⟨g, hgG, ?_⟩
      simp only [bandBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ici]
      intro v; exact (hb v).2
    obtain ⟨j, hj⟩ := exists_dominator (by omega) r α s c hcyc a hcnt
    exact ⟨c j, hS0S (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hj⟩
  have hNull : μ Null = 0 := by
    have := ae_scoreMeasure_mem_Icc n m
    rw [ae_iff] at this; exact this
  have hHigh : ∀ a, μ (High a) ≤ (k : ENNReal) ^ n * ENNReal.ofReal E := by
    intro a
    simp only [High]
    rw [scoreMeasure_column n m a U hU]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ g ∈ G, ν (bandBox n m k r g) ≤ ∑ _g ∈ G, ENNReal.ofReal E :=
          Finset.sum_le_sum fun g hg => bandBox_le n m k hk hr hrm α g (by
            simpa [G] using hg)
      _ = G.card * ENNReal.ofReal E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ENNReal) ^ n * ENNReal.ofReal E := by
          gcongr
          have : G.card ≤ k ^ n := by
            refine (Finset.card_filter_le _ _).trans ?_
            simp
          exact_mod_cast this
  have hCyc : μ Cycᶜ ≤ ENNReal.ofReal (k * Real.exp (-r)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Cycᶜ)]
    exact ENNReal.ofReal_le_ofReal (cyclic_compl_le n m k hn hk r hr hrm)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc μ (domEventScore α k n m)ᶜ ≤ μ (Cycᶜ ∪ (⋃ a, High a) ∪ Null) := measure_mono hsub
    _ ≤ μ Cycᶜ + μ (⋃ a, High a) + μ Null := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (k * Real.exp (-r)) + ∑ _a : Fin m, (k : ENNReal) ^ n * ENNReal.ofReal E
        + 0 := by
        rw [hNull]
        gcongr
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ => hHigh a)
    _ = ENNReal.ofReal (k * Real.exp (-r) + m * ((k : ℝ) ^ n * E)) := by
        rw [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem dominating_tendsto_one (α : ℝ) (k n : ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    (hγ : 1 < 2 * (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) * (((k : ℝ) - 1 - k * α) / ((k : ℝ) - 1))) :
    Tendsto (fun m => dominatingProb α k n m) atTop (𝓝 1) := by
  set γ := 2 * (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) * (((k : ℝ) - 1 - k * α) / ((k : ℝ) - 1))
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [dominatingProb_eq_score]
  set b : ℕ → ℝ := fun m => k * Real.exp (-(Real.log m - 1)) +
    (k : ℝ) ^ n * ((m : ℝ) * (1 * Real.log m / m) ^ (1 + (γ - 1)))
  refine tendsto_scoreProb_one_of_compl_le _ b ?_ ?_
  · have hlog : Tendsto (fun m : ℕ => Real.log m - 1) atTop atTop := by
      have := tendsto_atTop_add_const_right _ (-1)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [sub_eq_add_neg] using this
    have h1 : Tendsto (fun m : ℕ => Real.exp (-(Real.log m - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog)
    have h2 := tendsto_mul_log_div_rpow 1 (γ - 1) (by norm_num) (by linarith)
    have := (h1.const_mul (k : ℝ)).add (h2.const_mul ((k : ℝ) ^ n))
    simpa [b] using this
  · filter_upwards [eventually_ge_atTop (max k 3)] with m hm
    have hkm : k ≤ m := le_of_max_le_left hm
    have hm3 : 3 ≤ m := le_of_max_le_right hm
    have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hmR : (0 : ℝ) < m := by linarith
    have hlog1 : 1 < Real.log m := by
      rw [Real.lt_log_iff_exp_lt hmR]
      have := Real.exp_one_lt_d9; linarith
    set r := Real.log m - 1
    have hr : 0 < r := by simp only [r]; linarith
    have hrm : r < m := by
      have := Real.log_le_sub_one_of_pos hmR; simp only [r]; linarith
    have h := domScore_compl_le α k n m hk hkm hn hr hrm
    refine h.trans ?_
    simp only [b]
    apply add_le_add le_rfl
    have hE : cycC n m k r / ((k : ℝ) - 1) * (n * ((k : ℝ) - 1) - k * (α * n)) =
        Real.log (r / m) * γ := by
      rw [Real.log_div hr.ne' hmR.ne']
      simp only [cycC, γ]
      field_simp
    rw [hE, ← Real.rpow_def_of_pos (div_pos hr hmR), show (1 : ℝ) + (γ - 1) = γ by ring,
      one_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hmR.le
    apply Real.rpow_le_rpow (div_pos hr hmR).le _ (by linarith)
    apply div_le_div_of_nonneg_right _ hmR.le
    simp only [r]; linarith

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

theorem not_dom_of_AD_AR (n m k : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (hk : 0 < k)
    (hnk : (k : ℝ) < Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4) (α : ℝ)
    (hα : (((k : ℝ) - 1) / (2 * k) + (n : ℝ) ^ (-(1 : ℝ) / 3)) * n + 1 < α * n)
    (hc : 1 < (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n)
    (s : ScoreMatrix n m) (hD : s ∈ eventAD n m) (hR : s ∈ eventAR n m) :
    s ∉ domEventScore α k n m := by
  rintro ⟨S, hS, hdom⟩
  set a : Fin k → Fin m := fun i => S.orderEmbOfFin hS i
  have haS : ∀ i, a i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  have hSa : ∀ b ∈ S, ∃ i, a i = b := by
    intro b hb
    have : b ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin]; exact hb
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩
  choose β hβ hBβ hcard using fun i => hD (a i)
  have hbelow : ∀ i v, s v (a i) < β i v := by
    intro i v
    have : (Finset.univ.filter fun v => s v (a i) < β i v) = Finset.univ := by
      apply Finset.eq_univ_of_card; simpa using hcard i
    have hv : v ∈ Finset.univ.filter fun v => s v (a i) < β i v := by
      rw [this]; exact Finset.mem_univ v
    simpa using hv
  obtain ⟨β₀, hβ₀, hB₀, hcnt⟩ :=
    mixedDiscreteVectorDominates n m k (by omega) hk hnk β hβ hBβ
  obtain ⟨a0, ha0⟩ := hR β₀ hβ₀ hB₀
  set cn := (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n
  have key : ∀ i, cn - 1 ≤ ((Finset.univ.filter fun v => s v (a i) < s v a0).card : ℝ) := by
    intro i
    set A := Finset.univ.filter fun v => β i v ≤ β₀ v
    set B := Finset.univ.filter fun v => β₀ v < s v a0
    have hsub : A ∩ B ⊆ Finset.univ.filter fun v => s v (a i) < s v a0 := by
      intro v hv
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      linarith [hbelow i v]
    have h1 := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ n := by
      simpa using Finset.card_le_univ (A ∪ B)
    have h3 := Finset.card_le_card hsub
    have hA := hcnt i
    have hB : (n : ℝ) - 1 ≤ (B.card : ℝ) := ha0
    have : ((A.card + B.card : ℕ) : ℝ) ≤ (n + (Finset.univ.filter fun v =>
        s v (a i) < s v a0).card : ℕ) := by exact_mod_cast (by omega)
    push_cast at this
    linarith
  have ha0S : a0 ∉ S := by
    intro h
    obtain ⟨i, hi⟩ := hSa a0 h
    have := key i
    rw [hi] at this
    simp at this
    linarith
  obtain ⟨b, hbS, hb⟩ := hdom a0 ha0S
  obtain ⟨i, rfl⟩ := hSa b hbS
  have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun v => s v (a i) < s v a0)
  rw [Finset.card_univ, Fintype.card_fin] at hdisj
  have hsub : (Finset.univ.filter fun v => s v a0 < s v (a i)) ⊆
      Finset.univ.filter fun v => ¬ s v (a i) < s v a0 := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv ⊢
    exact hv.le
  have h4 := Finset.card_le_card hsub
  have h5 := key i
  have : ((Finset.univ.filter fun v => s v a0 < s v (a i)).card : ℝ) +
      ((Finset.univ.filter fun v => s v (a i) < s v a0).card : ℝ) ≤ n := by
    exact_mod_cast (by omega)
  have e : (((k : ℝ) - 1) / (2 * k) + (n : ℝ) ^ (-(1 : ℝ) / 3)) * n + 1 = n - cn + 1 := by
    simp only [cn]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp; ring
  linarith

theorem dominating_tendsto_zero (α : ℝ) (k n : ℕ) (hk : 0 < k) (hn : 2 ≤ n)
    (hnk : (k : ℝ) < Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4)
    (hα : (((k : ℝ) - 1) / (2 * k) + (n : ℝ) ^ (-(1 : ℝ) / 3)) * n + 1 < α * n)
    (hc : 1 < (((k : ℝ) + 1) / (2 * k) - (n : ℝ) ^ (-(1 : ℝ) / 3)) * n) :
    Tendsto (fun m => dominatingProb α k n m) atTop (𝓝 0) := by
  simp_rw [dominatingProb_eq_score]
  have hD := discretizationEventLimit n hn
  have hR := realCandidateBeatsDiscreteVector n (by omega)
  have hup : Tendsto (fun m => (1 - scoreProb n m (eventAD n m)) +
      (1 - scoreProb n m (eventAR n m))) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hD).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hR)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with m using scoreProb_nonneg n m _
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hsub : domEventScore α k n m ⊆ (eventAD n m)ᶜ ∪ (eventAR n m)ᶜ := by
      intro s hs
      by_contra hcon
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
      exact not_dom_of_AD_AR n m k hn hm hk hnk α hα hc s hcon.1 hcon.2 hs
    have h := measure_mono (μ := scoreMeasure n m) hsub
    have h2 := h.trans (measure_union_le _ _)
    rw [prob_compl_eq_one_sub (measurableSet_eventAD n m),
      prob_compl_eq_one_sub (measurableSet_eventAR n m)] at h2
    have h3 := ENNReal.toReal_mono (by finiteness) h2
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] at h3
    simpa [scoreProb] using h3

end WinningLimitAverage


namespace WinningLimitAverage
open MeasureTheory Filter Topology

theorem eventually_exp_gt (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) < Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4 := by
  have h1 := (tendsto_exp_mul_div_rpow_atTop 12 2 (by norm_num)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) / (n : ℝ) ^ 4)
      atTop atTop := by
    refine h1.congr' ?_
    filter_upwards with n
    simp only [Function.comp]
    congr 1
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  exact h2.eventually_gt_atTop _

theorem tendsto_rpow_neg_third :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards with n
  simp only [Function.comp]; congr 1; ring

theorem alphaDominatingThreshold_aux (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (α < ((k : ℝ) - 1) / (2 * k) →
        Tendsto (fun m : ℕ => dominatingProb α k n m) atTop (𝓝 1)) ∧
      (((k : ℝ) - 1) / (2 * k) < α →
        Tendsto (fun m : ℕ => dominatingProb α k n m) atTop (𝓝 0)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rcases lt_trichotomy α (((k : ℝ) - 1) / (2 * k)) with hlt | heq | hgt
  · -- positive side
    set ε := ((k : ℝ) - 1) / (2 * k) - α with hε
    have hεpos : 0 < ε := by linarith
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this; norm_num at hlt; linarith
    have hk1R : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    refine ⟨⌈(k : ℝ) / ε⌉₊, fun n hn => ⟨fun _ => ?_, fun h => absurd h (by linarith)⟩⟩
    have hnR : (k : ℝ) / ε < n := by
      have := Nat.lt_of_ceil_lt hn; exact this
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := lt_trans (by positivity) hnR
      exact_mod_cast this
    have hnε : (k : ℝ) < n * ε := by rwa [div_lt_iff₀ hεpos] at hnR
    apply dominating_tendsto_one α k n hk2 hn0
    set q := (n : ℝ) / k
    have hq : 0 < q := by positivity
    have hD1 : (⌈q⌉₊ : ℝ) < q + 1 := Nat.ceil_lt_add_one hq.le
    have hD0 : (0 : ℝ) < ⌈q⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hq
    have hη : ((k : ℝ) - 1 - k * α) / ((k : ℝ) - 1) = 1 / 2 + k * ε / ((k : ℝ) - 1) := by
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      rw [hε]; field_simp; ring
    rw [hη, show 2 * (q / ⌈q⌉₊) * (1 / 2 + k * ε / ((k : ℝ) - 1)) =
      (2 * q * (1 / 2 + k * ε / ((k : ℝ) - 1))) / ⌈q⌉₊ by ring, one_lt_div hD0]
    have hqk : q * k = n := by simp only [q]; field_simp
    have : 2 * q * (k * ε / ((k : ℝ) - 1)) = 2 * (n * ε) / ((k : ℝ) - 1) := by
      rw [← hqk]; field_simp
    have h3 : 1 ≤ 2 * (n * ε) / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · exact ⟨0, fun n _ => ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩⟩
  · -- negative side
    set ε := α - ((k : ℝ) - 1) / (2 * k) with hε
    have hεpos : 0 < ε := by linarith
    have E2 := eventually_exp_gt k
    have E3 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 : ℝ) / 3) + 1 / (n : ℝ) < ε := by
      have := tendsto_rpow_neg_third.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact this.eventually (gt_mem_nhds hεpos)
    have E4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 : ℝ) / 3) < 1 / 4 :=
      tendsto_rpow_neg_third.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((eventually_ge_atTop 8).and (E2.and (E3.and E4)))
    refine ⟨N, fun n hn => ⟨fun h => absurd h (by linarith), fun _ => ?_⟩⟩
    obtain ⟨h8, h2, h3, h4⟩ := hN n hn.le
    have hnR : (8 : ℝ) ≤ n := by exact_mod_cast h8
    have hn0 : (0 : ℝ) < n := by linarith
    apply dominating_tendsto_zero α k n hk (by omega) h2
    · have : ((n : ℝ) ^ (-(1 : ℝ) / 3) + 1 / n) * n < ε * n :=
        mul_lt_mul_of_pos_right h3 hn0
      rw [add_mul, div_mul_cancel₀ _ hn0.ne'] at this
      rw [hε] at this
      nlinarith
    · have hk2 : (1 : ℝ) / 2 ≤ ((k : ℝ) + 1) / (2 * k) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      nlinarith

end WinningLimitAverage

theorem solution (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (α < ((k : ℝ) - 1) / (2 * k) →
        Filter.Tendsto (fun m : ℕ => WinningLimitAverage.dominatingProb α k n m) Filter.atTop
          (nhds 1)) ∧
      (((k : ℝ) - 1) / (2 * k) < α →
        Filter.Tendsto (fun m : ℕ => WinningLimitAverage.dominatingProb α k n m) Filter.atTop
          (nhds 0)) :=
  WinningLimitAverage.alphaDominatingThreshold_aux k hk α hα0 hα1
