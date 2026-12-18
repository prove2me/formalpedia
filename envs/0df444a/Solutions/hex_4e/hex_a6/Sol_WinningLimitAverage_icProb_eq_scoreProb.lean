-- Prove2me | solution 1 for WinningLimitAverage.icProb_eq_scoreProb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:45:00.333821+00:00
-- url     : https://prove2.me/submissions/de934c28-ff95-4fe5-99d6-4522fabbe6e9

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture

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

/-- Tie-broken key: larger score first, then smaller index. -/
def scoreKey {m : ℕ} (x : Fin m → ℝ) (a : Fin m) : Lex (ℝ × Fin m) := toLex (-x a, a)

theorem scoreKey_injective {m : ℕ} (x : Fin m → ℝ) : Function.Injective (scoreKey x) := by
  intro a b h
  simp only [scoreKey, toLex_inj, Prod.mk.injEq] at h
  exact h.2

theorem scoreKey_lt_iff {m : ℕ} (x : Fin m → ℝ) (a b : Fin m) :
    scoreKey x a < scoreKey x b ↔ x b < x a ∨ (x a = x b ∧ a < b) := by
  simp only [scoreKey, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff, neg_inj]

/-- Position of `a`: number of candidates ranked ahead of it. -/
noncomputable def rankPos {m : ℕ} (x : Fin m → ℝ) (a : Fin m) : ℕ :=
  (Finset.univ.filter fun b => scoreKey x b < scoreKey x a).card

theorem rankPos_lt {m : ℕ} (x : Fin m → ℝ) (a : Fin m) : rankPos x a < m := by
  unfold rankPos
  have : (Finset.univ.filter fun b => scoreKey x b < scoreKey x a) ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have := h (Finset.mem_univ a)
    simp at this
  simpa using Finset.card_lt_card this

theorem rankPos_strictMono {m : ℕ} (x : Fin m → ℝ) (a b : Fin m)
    (h : scoreKey x a < scoreKey x b) : rankPos x a < rankPos x b := by
  unfold rankPos
  apply Finset.card_lt_card
  refine ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.trans h
  · have : a ∈ Finset.univ.filter fun c => scoreKey x c < scoreKey x b := by simp [h]
    have := hsub this
    simp at this

theorem rankPos_lt_iff {m : ℕ} (x : Fin m → ℝ) (a b : Fin m) :
    rankPos x a < rankPos x b ↔ scoreKey x a < scoreKey x b := by
  constructor
  · intro h
    rcases lt_trichotomy (scoreKey x a) (scoreKey x b) with h' | h' | h'
    · exact h'
    · rw [scoreKey_injective x h'] at h; exact absurd h (lt_irrefl _)
    · exact absurd (rankPos_strictMono x b a h') (not_lt.2 h.le)
  · exact rankPos_strictMono x a b

theorem rankPos_injective {m : ℕ} (x : Fin m → ℝ) : Function.Injective (rankPos x) := by
  intro a b h
  rcases lt_trichotomy (scoreKey x a) (scoreKey x b) with h' | h' | h'
  · exact absurd h (rankPos_strictMono x a b h').ne
  · exact scoreKey_injective x h'
  · exact absurd h (rankPos_strictMono x b a h').ne'

/-- The ranking induced by a score vector (ties broken by index). -/
noncomputable def rankPerm {m : ℕ} (x : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun a => ⟨rankPos x a, rankPos_lt x a⟩) (by
    rw [← Finite.injective_iff_bijective]
    intro a b h
    exact rankPos_injective x (by simpa using congrArg Fin.val h))

theorem rankPerm_lt_iff {m : ℕ} (x : Fin m → ℝ) (hx : Function.Injective x) (a b : Fin m) :
    rankPerm x a < rankPerm x b ↔ x b < x a := by
  show rankPos x a < rankPos x b ↔ _
  rw [rankPos_lt_iff, scoreKey_lt_iff]
  constructor
  · rintro (h | ⟨h, hab⟩)
    · exact h
    · rw [hx h] at hab; exact absurd hab (lt_irrefl _)
  · exact Or.inl


theorem unifIcc_singleton (y : ℝ) : unifIcc {y} = 0 := by
  rw [unifIcc, Measure.restrict_apply (measurableSet_singleton y)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

theorem pi_unif_eq_null {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (Measure.pi fun _ : Fin m => unifIcc) {x | x a = x b} = 0 := by
  have hmap : (Measure.pi fun _ : Fin m => unifIcc).map (fun x => (x a, x b)) =
      unifIcc.prod unifIcc := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hab
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  have : {x : Fin m → ℝ | x a = x b} = (fun x => (x a, x b)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [this, ← Measure.map_apply (by fun_prop) hdiag, hmap]
  rw [Measure.measure_prod_null hdiag]
  filter_upwards with y
  have : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by
    ext z; simp [eq_comm]
  simp [this, unifIcc_singleton]

theorem ae_injective (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), Function.Injective x := by
  have : ∀ a b : Fin m, ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unifIcc), a ≠ b → x a ≠ x b := by
    intro a b
    by_cases hab : a = b
    · exact ae_of_all _ fun x h => absurd hab h
    · have := pi_unif_eq_null hab
      rw [ae_iff]
      simpa [hab] using this
  have h2 := ae_all_iff.2 fun a => ae_all_iff.2 (this a)
  filter_upwards [h2] with x hx
  intro a b hxab
  by_contra hne
  exact hx a b hne hxab

theorem rankPerm_comp {m : ℕ} (x : Fin m → ℝ) (hx : Function.Injective x) (τ : Equiv.Perm (Fin m)) :
    rankPerm (fun a => x (τ a)) = rankPerm x * τ := by
  have hxτ : Function.Injective (fun a => x (τ a)) := hx.comp τ.injective
  ext a
  show rankPos (fun a => x (τ a)) a = rankPos x (τ a)
  unfold rankPos
  have h1 : ∀ b, scoreKey (fun a => x (τ a)) b < scoreKey (fun a => x (τ a)) a ↔
      x (τ a) < x (τ b) := by
    intro b
    rw [scoreKey_lt_iff]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact h
      · rw [hxτ h] at h'; exact absurd h' (lt_irrefl _)
    · exact Or.inl
  have h2 : ∀ b, scoreKey x b < scoreKey x (τ a) ↔ x (τ a) < x b := by
    intro b
    rw [scoreKey_lt_iff]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact h
      · rw [hx h] at h'; exact absurd h' (lt_irrefl _)
    · exact Or.inl
  simp_rw [h1, h2]
  apply Finset.card_bij (fun b _ => τ b)
  · intro b hb; simpa using hb
  · intro b _ c _ h; exact τ.injective h
  · intro c hc
    exact ⟨τ.symm c, by simpa using hc, by simp⟩

theorem measurableSet_rankPerm_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurableSet {x : Fin m → ℝ | rankPerm x = σ} := by
  set f : (Fin m → ℝ) → (Fin m × Fin m → Bool) :=
    fun x ab => decide (scoreKey x ab.1 < scoreKey x ab.2)
  have hf : Measurable f := by
    rw [measurable_pi_iff]
    rintro ⟨b, a⟩
    apply measurable_to_bool
    have : (fun x => decide (scoreKey x b < scoreKey x a)) ⁻¹' {true} =
        {x : Fin m → ℝ | x a < x b} ∪ ({x | x b = x a} ∩ {_x | b < a}) := by
      ext x; simp [scoreKey_lt_iff]
    rw [this]
    refine (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)).union
      ((measurableSet_eq_fun (measurable_pi_apply b) (measurable_pi_apply a)).inter ?_)
    by_cases h : b < a <;> simp [h]
  have : {x : Fin m → ℝ | rankPerm x = σ} =
      f ⁻¹' {c | ∀ a, (Finset.univ.filter fun b => c (b, a) = true).card = σ a} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, f, decide_eq_true_eq]
    constructor
    · intro h a; rw [← h]; rfl
    · intro h; ext a; exact h a
  rw [this]
  exact hf (Set.to_countable _).measurableSet


theorem measurePreserving_comp_perm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → ℝ => fun a => x (τ a))
      (Measure.pi fun _ : Fin m => unifIcc) (Measure.pi fun _ : Fin m => unifIcc) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => unifIcc) τ.symm
  convert h using 1
  ext x a
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

theorem rankPerm_fiber_eq {m : ℕ} (σ ρ : Equiv.Perm (Fin m)) :
    (Measure.pi fun _ : Fin m => unifIcc) {x | rankPerm x = σ} =
      (Measure.pi fun _ : Fin m => unifIcc) {x | rankPerm x = ρ} := by
  set ν := Measure.pi fun _ : Fin m => unifIcc
  set τ := ρ⁻¹ * σ
  have hmp := measurePreserving_comp_perm τ
  rw [← hmp.measure_preimage (measurableSet_rankPerm_eq σ).nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_injective m] with x hx
  show (rankPerm (fun a => x (τ a)) = σ) = (rankPerm x = ρ)
  rw [rankPerm_comp x hx τ]
  apply propext
  simp only [τ]
  constructor
  · intro h
    calc rankPerm x = rankPerm x * (ρ⁻¹ * σ) * σ⁻¹ * ρ := by group
      _ = ρ := by rw [h]; group
  · intro h; rw [h]; group

theorem rankPerm_fiber (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (Measure.pi fun _ : Fin m => unifIcc) {x | rankPerm x = σ} = ((m.factorial : ENNReal))⁻¹ := by
  set ν := Measure.pi fun _ : Fin m => unifIcc
  have hsum : ∑ ρ : Equiv.Perm (Fin m), ν {x | rankPerm x = ρ} = 1 := by
    have hU : (⋃ ρ : Equiv.Perm (Fin m), {x : Fin m → ℝ | rankPerm x = ρ}) = Set.univ := by
      ext x; simp
    have hU' : (⋃ ρ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        {x : Fin m → ℝ | rankPerm x = ρ}) = Set.univ := by simpa using hU
    rw [← measure_biUnion_finset, hU', measure_univ]
    · intro ρ _ ρ' _ h
      exact Set.disjoint_left.2 fun x h1 h2 => h (h1.symm.trans h2)
    · exact fun ρ _ => measurableSet_rankPerm_eq ρ
  have hconst : ∀ ρ, ν {x | rankPerm x = ρ} = ν {x | rankPerm x = σ} :=
    fun ρ => rankPerm_fiber_eq ρ σ
  simp_rw [hconst] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [mul_comm] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

theorem ae_scoreMeasure_injective (n m : ℕ) :
    ∀ᵐ s ∂(scoreMeasure n m), ∀ v, Function.Injective (s v) := by
  rw [ae_all_iff]; intro v
  have hv := measurePreserving_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin m => unifIcc) v
  exact hv.quasiMeasurePreserving.ae (ae_injective m)

/-- **Score model of the impartial culture.** -/
theorem icProb_eq_scoreProb (n m : ℕ) (E : Profile n m → Prop) (A : Set (ScoreMatrix n m))
    (hA : ∀ s : ScoreMatrix n m, (∀ v, Function.Injective (s v)) →
      ∀ P : Profile n m, (∀ v a b, P v a < P v b ↔ s v b < s v a) → (E P ↔ s ∈ A)) :
    icProb n m E = scoreProb n m A := by
  classical
  set μ := scoreMeasure n m
  set A' : Set (ScoreMatrix n m) := {s | E (fun v => rankPerm (s v))}
  have hAA' : A =ᵐ[μ] A' := by
    filter_upwards [ae_scoreMeasure_injective n m] with s hs
    show (s ∈ A) = E (fun v => rankPerm (s v))
    apply propext
    exact ((hA s hs (fun v => rankPerm (s v)) fun v a b => rankPerm_lt_iff (s v) (hs v) a b)).symm
  have hfib : ∀ P : Profile n m, μ {s | ∀ v, rankPerm (s v) = P v} =
      ((m.factorial : ENNReal))⁻¹ ^ n := by
    intro P
    have : {s : ScoreMatrix n m | ∀ v, rankPerm (s v) = P v} =
        Set.univ.pi fun v => {x | rankPerm x = P v} := by ext s; simp
    rw [this]
    unfold μ scoreMeasure
    rw [Measure.pi_pi]
    simp [rankPerm_fiber]
  have hA'U : A' = ⋃ P ∈ (Finset.univ.filter E : Finset (Profile n m)),
      {s | ∀ v, rankPerm (s v) = P v} := by
    ext s
    simp only [A', Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · intro h; exact ⟨_, h, fun v => rfl⟩
    · rintro ⟨P, hP, hs⟩
      have : (fun v => rankPerm (s v)) = P := funext hs
      rw [this]; exact hP
  have hμA' : μ A' = (Finset.univ.filter E).card * ((m.factorial : ENNReal))⁻¹ ^ n := by
    rw [hA'U, measure_biUnion_finset]
    · simp [hfib]
    · intro P _ Q _ hPQ
      exact Set.disjoint_left.2 fun s h1 h2 => hPQ (funext fun v => (h1 v).symm.trans (h2 v))
    · intro P _
      have : {s : ScoreMatrix n m | ∀ v, rankPerm (s v) = P v} =
          Set.univ.pi fun v => {x | rankPerm x = P v} := by ext s; simp
      rw [this]
      exact MeasurableSet.univ_pi fun v => measurableSet_rankPerm_eq _
  unfold scoreProb icProb
  rw [measure_congr hAA', hμA', ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [inv_pow, div_eq_mul_inv]

end WinningLimitAverage

theorem solution (n m : ℕ) (E : WinningLimitAverage.Profile n m → Prop)
    (A : Set (WinningLimitAverage.ScoreMatrix n m))
    (hA : ∀ s : WinningLimitAverage.ScoreMatrix n m, (∀ v, Function.Injective (s v)) →
      ∀ P : WinningLimitAverage.Profile n m, (∀ v a b, P v a < P v b ↔ s v b < s v a) →
        (E P ↔ s ∈ A)) :
    WinningLimitAverage.icProb n m E = WinningLimitAverage.scoreProb n m A :=
  WinningLimitAverage.icProb_eq_scoreProb n m E A hA
