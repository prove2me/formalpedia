-- Prove2me | solution 1 for RefractedLevy2010.Bridges.movingTailLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:06.684845+00:00
-- url     : https://prove2.me/submissions/5204edc3-610e-4a9b-aa7d-e38d42adfd91

import Theorems.hex_7f.hex_6a.Thm_LoeffenRenaud2010_Bridges_weighted_laplace_tail_bound
import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 550000

theorem solution (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ) (r : ℝ) (rn : ℕ → ℝ)
    (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hsr : s < r)
    (hR : Tendsto rn atTop (𝓝 r))
    (hFm : Measurable F) (hFC : ContinuousOn F (Ici 0)) (hFnm : ∀ n, Measurable (Fn n))
    (hN : ∀ x > 0, 0 ≤ F x) (hNn : ∀ n x, 0 < x → 0 ≤ Fn n x)
    (hI : IntegrableOn (fun x => Real.exp (-s*x)*F x) (Ioi 0))
    (hIn : ∀ᶠ n in atTop, IntegrableOn (fun x => Real.exp (-s*x)*Fn n x) (Ioi 0))
    (M : ℝ) (hM : 0 < M)
    (hMI : (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*F x) ≤ M)
    (hMn : ∀ᶠ n in atTop, (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*Fn n x) ≤ M)
    (hu : ∀ K : ℝ, 0 ≤ K → TendstoUniformlyOn Fn F atTop (Icc 0 K)) :
    Tendsto (fun n => ∫ x in Ioi a, Real.exp (-rn n*x)*Fn n x)
      atTop (𝓝 (∫ x in Ioi a, Real.exp (-r*x)*F x)) := by
  let e := (r-s)/2
  have he : 0 < e := half_pos (sub_pos.mpr hsr)
  have hre : s+e < r := by dsimp [e]; linarith
  have hnR : ∀ᶠ n in atTop, s+e < rn n := (tendsto_order.mp hR).1 _ hre
  let h₀ (x : ℝ) := Real.exp (-r*x)*F x
  let hn (n : ℕ) (x : ℝ) := Real.exp (-rn n*x)*Fn n x
  have hHm : Measurable h₀ := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul hFm
  have hnm (n : ℕ) : Measurable (hn n) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul (hFnm n)
  have hTail (K : ℝ) (hK : 0 ≤ K) : IntegrableOn h₀ (Ioi K) ∧
      0 ≤ (∫ x in Ioi K, h₀ x) ∧ (∫ x in Ioi K, h₀ x) ≤ Real.exp (-e*K)*M := by
    obtain ⟨hI',hB⟩ := LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound F s r K hsr.le hK hN hI
    refine ⟨hI',setIntegral_nonneg measurableSet_Ioi (fun x hx => mul_nonneg
      (Real.exp_pos _).le (hN x (hK.trans_lt hx))),hB.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hMI (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        dsimp [e]; nlinarith [mul_nonneg (sub_nonneg.mpr hsr.le) hK])) hM.le)
  have hTailn (K : ℝ) (hK : 0 ≤ K) : ∀ᶠ n in atTop,
      IntegrableOn (hn n) (Ioi K) ∧ 0 ≤ (∫ x in Ioi K, hn n x) ∧
        (∫ x in Ioi K, hn n x) ≤ Real.exp (-e*K)*M := by
    filter_upwards [hnR,hIn,hMn] with n hrn hi hm
    have hb : s ≤ rn n := by linarith
    obtain ⟨hi',hb'⟩ := LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound (Fn n) s (rn n) K
      hb hK (hNn n) hi
    refine ⟨hi',setIntegral_nonneg measurableSet_Ioi (fun x hx => mul_nonneg
      (Real.exp_pos _).le (hNn n x (hK.trans_lt hx))),hb'.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : -(rn n-s) ≤ -e) hK)) hM.le)
  have hFin (K : ℝ) (hAK : a ≤ K) :
      Tendsto (fun n => ∫ x in Ioc a K, hn n x) atTop (𝓝 (∫ x in Ioc a K, h₀ x)) := by
    let μ : Measure ℝ := volume.restrict (Ioc a K)
    have hKF : 0 ≤ K := ha.trans hAK
    haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
    have hCompact : IsCompact (Icc (0 : ℝ) K) := isCompact_Icc
    by_cases hE : a = K
    · simp [hE]
    have hClose := Metric.tendstoUniformlyOn_iff.mp (hu K hKF) 1 zero_lt_one
    -- A global bound on F over the compact is not needed: F plus one dominates each approximant.
    have hB (n : ℕ) (x : ℝ) (hx : x ∈ Ioc a K)
        (hrn : s + e < rn n) (hclose : dist (F x) (Fn n x) < 1) :
        ‖hn n x‖ ≤ ‖F x‖+1 := by
      have hx0 : 0 ≤ x := ha.trans hx.1.le
      have hrn0 : 0 ≤ rn n := by linarith
      have hl : ‖Fn n x‖ ≤ ‖F x‖+1 := (norm_le_norm_sub_add _ _).trans (by
        rw [add_comm (‖F x‖)]
        apply add_le_add_left
        simpa only [dist_eq_norm,norm_sub_rev] using hclose.le)
      simp only [hn,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
      · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrn0) hx0)
      · simpa only [Real.norm_eq_abs] using hl
    have hIB : IntegrableOn (fun x => ‖F x‖+1) (Ioc a K) := by
      have hFCI : IntegrableOn F (Ioc a K) :=
        ((hFC.mono (show Icc a K ⊆ Ici (0 : ℝ) from fun x hx => ha.trans hx.1)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      exact hFCI.norm.add (integrable_const 1)
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖+1)
    · exact Eventually.of_forall fun n => (hnm n).aestronglyMeasurable
    · filter_upwards [hnR,hClose] with n hrn hcl
      exact (ae_restrict_iff' measurableSet_Ioc).2 <| Eventually.of_forall fun x hx =>
        hB n x hx hrn (by
          have H := hcl x (show x ∈ Icc (0 : ℝ) K from ⟨ha.trans hx.1.le,hx.2⟩)
          simpa only [dist_comm] using H)
    · exact hIB
    · refine (ae_restrict_iff' measurableSet_Ioc).2 <| Eventually.of_forall fun x hx => ?_
      have hp := (hu K hKF).tendsto_at (show x ∈ Icc (0 : ℝ) K from ⟨ha.trans hx.1.le,hx.2⟩)
      exact (hR.neg.mul_const x).rexp.mul hp
  rw [Metric.tendsto_nhds]
  intro η hη
  have hh : Tendsto (fun K : ℝ => Real.exp (-e*K)*M) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos he)).2 tendsto_id)
    simpa only [zero_mul,Function.comp_def,id_eq] using h.mul_const M
  obtain ⟨K,hK,hbound⟩ := ((eventually_ge_atTop (a+1)).and
    ((tendsto_order.mp hh).2 (η/4) (by positivity))).exists
  have hAK : a ≤ K := by linarith
  have hK0 := ha.trans hAK
  have hG := Metric.tendsto_nhds.mp (hFin K hAK) (η/4) (by positivity)
  obtain ⟨_,hh₀,hh₁⟩ := hTail K hK0
  filter_upwards [hG,hTailn a ha,hTailn K hK0] with n hnd hA' hK'
  have hEq₀ :
      (∫ x in Ioi a, h₀ x) = (∫ x in Ioc a K, h₀ x) + (∫ x in Ioi K, h₀ x) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hTail a ha).1.mono_set Ioc_subset_Ioi_self) (hTail K hK0).1, Ioc_union_Ioi_eq_Ioi hAK]
  have hEqn :
      (∫ x in Ioi a, hn n x) = (∫ x in Ioc a K, hn n x) + (∫ x in Ioi K, hn n x) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hA'.1.mono_set Ioc_subset_Ioi_self) hK'.1, Ioc_union_Ioi_eq_Ioi hAK]
  change dist (∫ x in Ioi a, hn n x) (∫ x in Ioi a, h₀ x) < η
  rw [hEqn,hEq₀,Real.dist_eq,abs_lt]
  have hBd := abs_lt.mp (by simpa only [Real.dist_eq] using hnd :
    |(∫ x in Ioc a K, hn n x) - (∫ x in Ioc a K, h₀ x)| < η/4)
  constructor <;> linarith [hK'.2.1,hK'.2.2]
