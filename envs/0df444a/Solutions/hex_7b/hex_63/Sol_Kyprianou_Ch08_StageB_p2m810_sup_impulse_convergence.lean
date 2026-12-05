-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_sup_impulse_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:55.683808+00:00
-- url     : https://prove2.me/submissions/088c2890-8e43-4c18-aea6-c27895370dcd

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_7b.hex_e4.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_bounds_actual_reflection
import Theorems.hex_af.hex_87.Thm_Kyprianou_Ch08_StageB_sup_impulse_payoff_measurable
import Theorems.hex_3b.hex_aa.Thm_Kyprianou_Ch08_StageB_strict_ruin_upper_lag_payoff_converges
import Theorems.hex_58.hex_a1.Thm_Kyprianou_Ch08_StageB_strict_ruin_upper_lag_payoff_dominated
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch08.StorageV2
open scoped NNReal ENNReal Topology

private theorem impulse_as_if {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q θ x a d : ℝ) (w : Ω) :
    let T : ℝ≥0∞ := supImpulseRuin X x a d w
    supImpulsePayoff X q θ x a d w =
      if T = ⊤ then 0 else Real.exp (-q * (T.toNNReal : ℝ) -
        θ * (a - supImpulseReserve X x a d T.toNNReal w)) := by
  dsimp only
  unfold supImpulsePayoff
  cases supImpulseRuin X x a d w using WithTop.recTopCoe
  · change (0 : ℝ) = if (⊤ : ℝ≥0∞) = ⊤ then 0 else _
    rw [if_pos rfl]
  · simp [ENNReal.toNNReal_coe]

private theorem actual_as_if {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q θ x a : ℝ) (w : Ω) :
    let T : ℝ≥0∞ := reflectedSupExit X x a w
    reflectedSupJointPayoff X q θ x a w =
      if T = ⊤ then 0 else Real.exp (-q * (T.toNNReal : ℝ) -
        θ * reflectAtSup X x T.toNNReal w) := by
  dsimp only
  unfold reflectedSupJointPayoff
  cases reflectedSupExit X x a w using WithTop.recTopCoe
  · change (0 : ℝ) = if (⊤ : ℝ≥0∞) = ⊤ then 0 else _
    rw [if_pos rfl]
  · simp [ENNReal.toNNReal_coe]

private theorem clock_reflect_as_reserve {Ω : Type} (X : ℝ≥0 → Ω → ℝ)
    (w : Ω) (x a : ℝ) :
    tauMinus (fun t (_ : Unit) => a - reflectAtSup X x t w) 0 () =
      reflectedSupExit X x a w := by
  unfold tauMinus reflectedSupExit tauPlus
  simp only [sub_neg]

private theorem impulse_as_unit {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q θ x a d : ℝ) (w : Ω) :
    let T : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => supImpulseReserve X x a d t w) 0 ()
    supImpulsePayoff X q θ x a d w =
      if T = ⊤ then 0 else Real.exp (-q * (T.toNNReal : ℝ) -
        θ * (a - supImpulseReserve X x a d T.toNNReal w)) :=
  impulse_as_if X q θ x a d w

private theorem actual_as_unit {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q θ x a : ℝ) (w : Ω) :
    let T : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => a - reflectAtSup X x t w) 0 ()
    reflectedSupJointPayoff X q θ x a w =
      if T = ⊤ then 0 else Real.exp (-q * (T.toNNReal : ℝ) -
        θ * (a - (a - reflectAtSup X x T.toNNReal w))) := by
  let T : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => a - reflectAtSup X x t w) 0 ()
  change _ = if T = ⊤ then 0 else _
  rw [sub_sub_cancel]
  unfold T
  rw [show @Eq ℝ≥0∞ (tauMinus (fun t (_ : Unit) => a - reflectAtSup X x t w) 0 ())
    (reflectedSupExit X x a w) from clock_reflect_as_reserve X w x a]
  exact actual_as_if X q θ x a w

private theorem compact_path_right_reflect (f : ℝ≥0 → ℝ) (h : IsCadlag f)
    (x : ℝ) :
    let X := fun t (_ : Unit) => f t
    (∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) ∧
      (∀ t, ContinuousWithinAt (fun s => reflectAtSup X x s ()) (Ici t) t) := by
  intro X
  have hset (t : ℝ≥0) :
      Set.range (fun s : Icc (0 : ℝ≥0) t => f s.1) =
      {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s} := by
    ext z
    constructor
    · rintro ⟨⟨s, hs⟩, rfl⟩; exact ⟨s, hs.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, zero_le, hs⟩, rfl⟩
  have hb (t : ℝ≥0) := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f
    (fun s => (h s).1) (fun s => (h s).2) t
  have hbd (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s} := hset t ▸ hb t
  let M := fun t => runningSup X t ()
  have hm : Monotone M := by
    intro s t hst
    refine csSup_le ⟨f s, s, le_rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact le_csSup (hbd t) ⟨u, hu.trans hst, rfl⟩
  have hdom : ∀ t, f t ≤ M t := fun t => le_csSup (hbd t) ⟨t, le_rfl, rfl⟩
  have hrepr : ∀ t, M t = ⨆ s : Icc (0 : ℝ≥0) t, f s.1 := fun t => by
    change sSup _ = sSup (Set.range _)
    rw [hset]
  refine ⟨hbd, fun t => ?_⟩
  have hr := AvramDividend.Classical.runningSup_right_continuous_of_right_continuous f M
    hm hdom hrepr (fun t => (h t).1) t
  exact (continuousWithinAt_const.max hr).sub (h t).1

theorem solution : SupImpulseConvergenceObligation := by
  intro Ω m P iP D q θ x a hq ha hx hxa hcoarse
  obtain ⟨Z, hZm, hZ0, hZc, hZe⟩ := original_measurable_allpath_cadlag_version P D.X D.levy
  have h0 (w : Ω) : Z 0 w = 0 := congrFun hZ0 w
  have hBound (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = Z s w} :=
    (compact_path_right_reflect (fun s => Z s w) (hZc w) x).1 t
  have hrc (w : Ω) (t : ℝ≥0) : ContinuousWithinAt
      (fun s => reflectAtSup Z x s w) (Ici t) t :=
    (compact_path_right_reflect (fun s => Z s w) (hZc w) x).2 t
  have hcov (w : Ω) (hw : ∀ t, Z t w = D.X t w) (v d : ℝ) :
      supImpulsePayoff Z v θ x a d w = supImpulsePayoff D.X v θ x a d w := by
    simp only [supImpulsePayoff, supImpulseRuin, supImpulseReserve, supImpulsePayments,
      tauMinus, tauPlus, hw]
  have hcsrc : Integrable (supImpulsePayoff Z 0 θ x a 1) P :=
    hcoarse.congr (hZe.mono fun w hw => (hcov w hw 0 1).symm)
  have hcoarseEq : ∀ n : ℕ, (((2 ^ n : ℕ) : ℝ) * supImpulseSpacing n) = 1 := by
    intro n
    norm_num [supImpulseSpacing, ← mul_pow]
  have he0 : Tendsto supImpulseSpacing atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he1 (n : ℕ) : supImpulseSpacing n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hem (n : ℕ) : 0 < supImpulseSpacing n := by unfold supImpulseSpacing; positivity
  let U := fun w t => a - reflectAtSup Z x t w
  let V := fun n w t => supImpulseReserve Z x a (supImpulseSpacing n) t w
  have hp (w : Ω) (n : ℕ) (t : ℝ≥0) :=
    sup_impulse_reserve_bounds_actual_reflection Z w x a (supImpulseSpacing n) hx (hem n)
      (h0 w) (fun s => (hZc w s).1) (hBound w) t
  have hP (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (U w) (Ici t) t :=
    continuousWithinAt_const.sub (hrc w t)
  have hStart (w : Ω) : 0 ≤ U w 0 := by
    have hs : {z : ℝ | ∃ r : ℝ≥0, r ≤ 0 ∧ z = Z r w} = {0} := by
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩; simp [le_antisymm hr zero_le, h0]
      · intro hz; exact ⟨0, le_rfl, by rw [h0]; exact Set.mem_singleton_iff.mp hz⟩
    change 0 ≤ a - (max x (runningSup Z 0 w) - Z 0 w)
    unfold runningSup
    rw [hs, csSup_singleton, max_eq_left hx, h0, sub_zero]
    exact sub_nonneg.mpr hxa
  have hNested (w : Ω) (n : ℕ) (t : ℝ≥0) : V n w t ≤ V 0 w t := by
    have hh := (hp w n t).2.2 (2 ^ n) (by positivity)
    rw [hcoarseEq n] at hh
    simpa only [V, supImpulseSpacing, pow_zero] using hh
  let bound := fun w => Real.exp (|θ| * (a + 1)) + Real.exp |θ| * supImpulsePayoff Z 0 θ x a 1 w
  have hbi : Integrable bound P := (integrable_const _).add (hcsrc.const_mul _)
  have hbm (n : ℕ) : AEStronglyMeasurable (supImpulsePayoff Z q θ x a (supImpulseSpacing n)) P :=
    (sup_impulse_payoff_measurable Z q θ x a (supImpulseSpacing n) (hem n) hZm
      (fun w t => (hZc w t).1) hBound).aestronglyMeasurable
  have hdom (w : Ω) (n : ℕ) : ‖supImpulsePayoff Z q θ x a (supImpulseSpacing n) w‖ ≤ bound w := by
    have hh := strict_ruin_upper_lag_payoff_dominated (U w) (fun n t => V n w t) q θ a hq ha.le
      (hStart w) (fun n t => (hp w n t).1)
      (fun n t => (hp w n t).2.1.trans (by dsimp only [U]; linarith [he1 n])) (hNested w) (hP w) n
    let J := fun (d : ℝ) (m : ℕ) =>
      let τ : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => V m w t) 0 ()
      if τ = ⊤ then 0 else Real.exp (-d * (τ.toNNReal : ℝ) - θ * (a - V m w τ.toNNReal))
    change |J q n| ≤ Real.exp (|θ| * (a + 1)) + Real.exp |θ| * J 0 0 at hh
    have hJ (d : ℝ) (m : ℕ) :
        supImpulsePayoff Z d θ x a (supImpulseSpacing m) w = J d m :=
      impulse_as_unit Z d θ x a (supImpulseSpacing m) w
    rw [← hJ q n, ← hJ 0 0] at hh
    simpa only [Real.norm_eq_abs, bound, supImpulseSpacing, pow_zero] using hh
  have hlim (w : Ω) : Tendsto (fun n => supImpulsePayoff Z q θ x a (supImpulseSpacing n) w)
      atTop (𝓝 (reflectedSupJointPayoff Z q θ x a w)) := by
    have h := strict_ruin_upper_lag_payoff_converges (U w) (fun n t => V n w t)
      supImpulseSpacing q θ a he0 (fun n t => (hp w n t).1) (fun n t => (hp w n t).2.1) (hP w)
    simpa only [U, V, impulse_as_unit, actual_as_unit] using h
  have hz := tendsto_integral_of_dominated_convergence bound hbm hbi
    (fun n => Filter.Eventually.of_forall (fun w => hdom w n)) (Filter.Eventually.of_forall hlim)
  have hE : (∫ w, reflectedSupJointPayoff Z q θ x a w ∂P) =
      (∫ w, reflectedSupJointPayoff D.X q θ x a w ∂P) := by
    apply integral_congr_ae
    filter_upwards [hZe] with w hw
    simp only [reflectedSupJointPayoff, reflectedSupExit, reflectAtSup, tauPlus, runningSup, hw]
  rw [hE] at hz
  refine hz.congr' (Filter.Eventually.of_forall (fun n => ?_))
  exact integral_congr_ae (hZe.mono fun w hw => hcov w hw q (supImpulseSpacing n))
