-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.zero_start_population_cluster
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:21:53.344557+00:00
-- url     : https://prove2.me/submissions/b26df683-fb72-4e0b-a071-deff6236937f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_55.hex_08.Thm_Kyprianou_Ch10_Grey_compact_population_laplace_cluster
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_f2.hex_63.Thm_Kyprianou_Ch10_Grey_small_laplace_limit_gives_finite_population
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {ι : Type} (P : Time → ProbabilityMeasure (ι → Mass))
    (u : ι → Time → Time) (J : ι → Time → Mass) (hJ : ∀ t θ, J t θ ≤ 1)
    (hJ0 : ∀ t, J t 0 = 1) (hCont : ∀ t, ContinuousAt (J t) 0)
    (hL : ∀ (x : Time), 0 < x → ∀ t θ,
      (∫⁻ p, expNegMass θ (p t) ∂(P x : Measure (ι → Mass))) =
        expNegMass (u t θ) (x : Mass) * J t θ) :
    ∃ ν : ProbabilityMeasure (ι → Mass), ∀ t θ,
      (∫⁻ p, expNegMass θ (p t) ∂(ν : Measure (ι → Mass))) = J t θ := by
  classical
  let x : ℕ → Time := fun n => 1 / ((n : Time) + 1)
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hX : Tendsto x atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ν,U,hU,H⟩ := Kyprianou.Ch10.Grey.compact_population_laplace_cluster (fun n => P (x n))
  refine ⟨ν,?_⟩
  have hFin (q : Time) (z : Mass) : expNegMass q z ≤ 1 := by
    unfold expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg)))
  have hPos (t : ι) (θ : Time) (hθ : 0 < θ) :
      (∫⁻ p, expNegMass θ (p t) ∂(ν : Measure (ι → Mass))) = J t θ := by
    have K (m : ProbabilityMeasure (ι → Mass)) :
        (∫ p, (expNegMass θ (p t)).toReal ∂(m : Measure (ι → Mass))) =
          (∫⁻ p, expNegMass θ (p t) ∂(m : Measure (ι → Mass))).toReal := by
      refine integral_toReal (((Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous θ hθ).1.measurable.comp
        (measurable_pi_apply t)).aemeasurable) (Eventually.of_forall fun p => (hFin θ (p t)).trans_lt ENNReal.one_lt_top)
    have hStart : Continuous (fun y : Time => (expNegMass (u t θ) (y : Mass)).toReal) := by
      have He : (fun y : Time => (expNegMass (u t θ) (y : Mass)).toReal) =
          fun y : Time => Real.exp (-((u t θ : Time) : ℝ) * (y : ℝ)) := by
        funext y
        simp [expNegMass, (Real.exp_pos _).le]
      rw [He]
      fun_prop
    have hLimit : Tendsto (fun n => ∫ p, (expNegMass θ (p t)).toReal ∂(P (x n) : Measure (ι → Mass)))
        (U : Filter ℕ) (nhds (J t θ).toReal) := by
      have HH := (hStart.continuousAt.tendsto.comp (hX.mono_left hU)).mul_const (J t θ).toReal
      have Hval : (expNegMass (u t θ) ((0 : Time) : Mass)).toReal * (J t θ).toReal =
          (J t θ).toReal := by simp [expNegMass]
      rw [Hval] at HH
      refine HH.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_apply]
      rw [K,hL _ (hx n),ENNReal.toReal_mul]
    have E := tendsto_nhds_unique (H t θ hθ) hLimit
    rw [K] at E
    refine (ENNReal.toReal_eq_toReal_iff' ?_ ((hJ t θ).trans_lt ENNReal.one_lt_top).ne).mp E
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ : ι → Mass, (1 : Mass) ∂(ν : Measure (ι → Mass)) := lintegral_mono fun p => hFin θ (p t)
      _ < ⊤ := by simp
  intro t θ
  by_cases hθ : 0 < θ
  · exact hPos t θ hθ
  have hθ0 : θ = 0 := le_antisymm (le_of_not_gt hθ) zero_le
  subst θ
  have hT : Tendsto (fun θ : Time => ∫⁻ p, expNegMass θ (p t) ∂(ν : Measure (ι → Mass)))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 1) := by
    have HH : Tendsto (J t) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (J t 0)) :=
      (hCont t).tendsto.mono_left nhdsWithin_le_nhds
    rw [hJ0] at HH
    refine HH.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hPos t q hq).symm
  have hF := Kyprianou.Ch10.Grey.small_laplace_limit_gives_finite_population
    (ν : Measure (ι → Mass)) (fun p => p t) (measurable_pi_apply t) hT
  calc
    _ = (∫⁻ _ : ι → Mass, (1 : Mass) ∂(ν : Measure (ι → Mass))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hF] with p hp
      simp [expNegMass,hp]
    _ = J t 0 := by simp [hJ0]
