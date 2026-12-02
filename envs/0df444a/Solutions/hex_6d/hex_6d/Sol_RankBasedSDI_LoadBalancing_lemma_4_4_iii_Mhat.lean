-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_iii_Mhat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:25:29.78239+00:00
-- url     : https://prove2.me/submissions/2cb1a449-54d7-4b8b-b33b-b3dd34598759

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_43.hex_f1.Thm_RankBasedSDI_LoadBalancing_lemma_4_3
import Theorems.hex_1d.hex_f7.Thm_RankBasedSDI_LoadBalancing_doob_maximal_ineq_rc
import Theorems.hex_cc.hex_0c.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Mhat_second_moment
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_Mhat
open RankBasedSDI.LoadBalancing

theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

/-- The Lipschitz estimate for the scaled routing compensator on the nonnegative half-line. -/
theorem phat_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (ω : Ω) (i : Fin N) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |Phat S n ω u i - Phat S n ω s i| ≤ ((S.lam0 n : ℝ) / Real.sqrt n) * |u - s| := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hb
    have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
      Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
    have h1 : IntegrableOn q' (Set.uIcc a b) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _
    have h2 : IntegrableOn q (Set.uIcc a b) := by
      refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
      simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
    exact h2.intervalIntegrable
  have e : Phat S n ω u i - Phat S n ω s i =
      ((S.lam0 n : ℝ) / Real.sqrt n) * ∫ x in s..u, q x := by
    simp only [Phat]
    rw [← mul_sub]
    congr 1
    exact intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)
  rw [e, abs_mul, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _))
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this


/-- The routed arrival counts are right-continuous. -/
theorem A_rc {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (S.A n i ω) (Set.Ici t) t := by
  filter_upwards [S.routing n i] with ω hω t ht
  have hP := S.A0_poisson n
  obtain ⟨k, hk⟩ := hP.2.1 ω t ht
  have hc := hP.2.2.2.1 ω t ht
  have hev : ∀ᶠ u in 𝓝[Set.Ici t] t, |S.A0 n ω u - S.A0 n ω t| < 1 / 2 := by
    have h2 := (hc.tendsto.sub_const (S.A0 n ω t)).abs
    simp only [sub_self, abs_zero] at h2
    exact h2.eventually (gt_mem_nhds (by norm_num))
  have heq : S.A n i ω =ᶠ[𝓝[Set.Ici t] t] fun _ => S.A n i ω t := by
    filter_upwards [hev, self_mem_nhdsWithin] with u hu hut
    have hu0 : 0 ≤ u := ht.trans hut
    obtain ⟨k', hk'⟩ := hP.2.1 ω u hu0
    have hkk : k' = k := by
      rw [hk, hk'] at hu
      have : |((k' : ℤ) : ℝ) - ((k : ℤ) : ℝ)| < 1 / 2 := by exact_mod_cast hu
      rw [← Int.cast_sub, ← Int.cast_abs] at this
      have h3 : |(k' : ℤ) - k| < 1 := by
        have : ((|(k' : ℤ) - k| : ℤ) : ℝ) < 1 := by linarith
        exact_mod_cast this
      have := abs_lt.1 h3
      omega
    rw [hω u hu0, hω t ht]
    unfold routedCount
    rw [hk', hk, hkk]
  exact (continuousWithinAt_const (b := S.A n i ω t)).congr_of_eventuallyEq heq rfl

theorem phat_rc {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (ω : Ω) (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun u => Phat S n ω u i) (Set.Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro e he
  set c : ℝ := (S.lam0 n : ℝ) / Real.sqrt n + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨e / c, by positivity, fun u hu hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hl := phat_lip S n ω i t u ht (ht.trans hu)
  have h1 : ((S.lam0 n : ℝ) / Real.sqrt n) * |u - t| ≤ c * |u - t| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h2 : c * |u - t| < e := by
    rw [lt_div_iff₀ hc0] at hd; linarith
  linarith

theorem M_rc {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0,
      ContinuousWithinAt (fun r : ℝ≥0 => Mhat S n ω r i) (Set.Ici s) s := by
  filter_upwards [A_rc S n i] with ω hω s
  have hreal : ContinuousWithinAt (fun u : ℝ => Mhat S n ω u i) (Set.Ici (s : ℝ)) s := by
    simp only [Mhat, Ahat]
    exact ((hω s s.2).div_const _).sub (phat_rc S n ω i s s.2)
  exact hreal.comp continuous_subtype_val.continuousWithinAt
    (fun r hr => Set.mem_Ici.2 (NNReal.coe_le_coe.2 hr))

/-- `|x| ≤ x²/c + c` for `c > 0`. -/
theorem abs_le_sq_div {x c : ℝ} (hc : 0 < c) : |x| ≤ x ^ 2 / c + c := by
  rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
  have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [sq_nonneg (|x| - c / 2), abs_nonneg x]

end Aux_RankBasedSDI_Mhat

open Aux_RankBasedSDI_Mhat RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    UocInProb S.P (Mhat S) (fun _ _ => 0) := by
  haveI := S.isProbability
  intro t ht ε hε
  -- `n⁻¹ λⁿ₀ → 0`
  have hg : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (S.lam0 n : ℝ) * t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((S.lam0 n : ℝ) / Real.sqrt n) * (Real.sqrt n)⁻¹ * t)
        atTop (𝓝 (H.lam0 * 0 * t)) := by
      refine (H.tendsto_lam0Hat.mul ?_).mul_const t
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    show (S.lam0 n : ℝ) / Real.sqrt n * (Real.sqrt n)⁻¹ * t = (n : ℝ)⁻¹ * S.lam0 n * t
    rw [div_eq_mul_inv, mul_assoc (S.lam0 n : ℝ), ← mul_inv, hsq]; ring
  -- `E|M̂ⁿᵢ(t)| → 0`
  have hL1 : ∀ i : Fin N, Tendsto (fun n => ∫ ω, |Mhat S n ω t i| ∂S.P) atTop (𝓝 0) := by
    intro i
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (integral_nonneg fun _ => abs_nonneg _), fun a ha => ?_⟩
    set c : ℝ := a / 2 with hc
    have hc0 : 0 < c := by positivity
    filter_upwards [hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c * (a / 2)))]
      with n hn
    obtain ⟨hint2, hbd⟩ := lemma_4_4_iii_Mhat_second_moment S n i t ht
    obtain ⟨F, -, hint1, hmart, -⟩ := lemma_4_3 S n i
    have hint : Integrable (fun ω => Mhat S n ω t i) S.P := by
      simpa [Real.coe_toNNReal _ ht] using hint1 t.toNNReal
    calc ∫ ω, |Mhat S n ω t i| ∂S.P ≤ ∫ ω, (Mhat S n ω t i ^ 2 / c + c) ∂S.P :=
          integral_mono hint.abs ((hint2.div_const c).add (integrable_const c))
            fun ω => abs_le_sq_div hc0
      _ = (∫ ω, Mhat S n ω t i ^ 2 ∂S.P) / c + c := by
          rw [integral_add (hint2.div_const c) (integrable_const c), integral_div,
            integral_const, probReal_univ, one_smul]
      _ ≤ ((n : ℝ)⁻¹ * (S.lam0 n : ℝ) * t) / c + c := by gcongr
      _ < a := by
          have h3 : ((n : ℝ)⁻¹ * (S.lam0 n : ℝ) * t) / c < a / 2 := by
            rw [div_lt_iff₀ hc0]; linarith
          linarith
  -- Doob's inequality for each coordinate
  set δ : ℝ := ε / (2 * ((N : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hbound : ∀ n, S.P {ω | ENNReal.ofReal ε ≤ supDist (Mhat S n ω) (fun _ _ => 0) t} ≤
      ∑ i : Fin N, ENNReal.ofReal ((∫ ω, |Mhat S n ω t i| ∂S.P) / δ) := by
    intro n
    have hsub : {ω | ENNReal.ofReal ε ≤ supDist (Mhat S n ω) (fun _ _ => 0) t} ⊆
        ⋃ i : Fin N, {ω | ∃ s ≤ t.toNNReal, δ < |Mhat S n ω (s : ℝ) i|} := by
      intro ω hω
      have hω' : ENNReal.ofReal (ε / 2) < supDist (Mhat S n ω) (fun _ _ => 0) t :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)) hω
      unfold supDist at hω'
      obtain ⟨s, hs'⟩ := lt_iSup_iff.1 hω'
      obtain ⟨hs, hs2⟩ := lt_iSup_iff.1 hs'
      have hsum : ε / 2 < ∑ i, |Mhat S n ω s i - 0| :=
        (ENNReal.ofReal_lt_ofReal_iff'.1 hs2).1
      by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hcon
      have hle : ∀ i, |Mhat S n ω s i - 0| ≤ δ := by
        intro i
        rw [sub_zero]
        have := hcon i s.toNNReal (Real.toNNReal_le_toNNReal (Set.mem_Icc.1 hs).2)
        rwa [Real.coe_toNNReal _ (Set.mem_Icc.1 hs).1] at this
      have : ∑ i, |Mhat S n ω s i - 0| ≤ N * δ := by
        calc ∑ i, |Mhat S n ω s i - 0| ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => hle i
          _ = N * δ := by simp
      have h2 : (N : ℝ) * δ < ε / 2 := by
        rw [hδ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_))
    obtain ⟨F, -, -, hmart, -⟩ := lemma_4_3 S n i
    have := doob_maximal_ineq_rc S.P F (fun (r : ℝ≥0) ω => Mhat S n ω r i) hmart (M_rc S n i)
      t.toNNReal hδ0
    simpa [Real.coe_toNNReal _ ht] using this
  have hsum : Tendsto (fun n => ∑ i : Fin N, ENNReal.ofReal ((∫ ω, |Mhat S n ω t i| ∂S.P) / δ))
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ =>
      (ENNReal.tendsto_ofReal ((hL1 i).div_const δ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    hbound
