-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.finite_slope_iff_large_jump_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:31:36.587242+00:00
-- url     : https://prove2.me/submissions/911e516d-5c12-499d-830e-f2cf418fcf86

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_79.hex_1b.Thm_Kyprianou_Ch10_Grey_branching_slope_splits_at_one
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private noncomputable def B (θ z : Time) : ℝ :=
  (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ)
private noncomputable def S (T : Mechanism.Parameters) (θ : Time) : ℝ :=
  ∫ z in Iio (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps
private noncomputable def L (T : Mechanism.Parameters) (θ : Time) : ℝ :=
  ∫ z in Ici (1 : Time), B θ z ∂T.jumps
private noncomputable def D (T : Mechanism.Parameters) (θ : Time) : ℝ :=
  (Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ)
private noncomputable def Q (T : Mechanism.Parameters) (θ : Time) : ℝ :=
  -T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 + S T θ

private theorem split_eventually (T : Mechanism.Parameters) :
    D T =ᶠ[nhdsWithin (0 : Time) (Ioi 0)] fun θ => Q T θ - L T θ := by
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with θ hθ
  exact (Kyprianou.Ch10.Grey.branching_slope_splits_at_one T).1 θ hθ

private theorem small_tendsto (T : Mechanism.Parameters) :
    Tendsto (Q T) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (-T.drift)) := by
  have h : Tendsto (fun θ : Time => (θ : ℝ)) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (0 : ℝ)) := by
    simpa only [NNReal.coe_zero] using
      (NNReal.continuous_coe.continuousAt (x := (0 : Time))).tendsto.mono_left nhdsWithin_le_nhds
  have hsmall := (Kyprianou.Ch10.Grey.branching_slope_splits_at_one T).2.1
  change Tendsto (fun θ : Time => -T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
    S T θ) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (-T.drift))
  simpa [S] using
    ((tendsto_const_nhds.add ((h.const_mul (T.gaussianVariance : ℝ)).div_const 2)).add hsmall)

private theorem hmeasB (θ : Time) : Measurable (B θ) := by
  unfold B
  fun_prop

private theorem B_nonnegative (θ z : Time) : 0 ≤ B θ z := by
  by_cases hθ : θ = 0
  · simp [B,hθ]
  · exact ((Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).2.1 θ
      (pos_iff_ne_zero.mpr hθ)).1

private theorem B_le_z (θ z : Time) : B θ z ≤ (z : ℝ) := by
  by_cases hθ : θ = 0
  · simp [B,hθ]
  · exact ((Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).2.1 θ
      (pos_iff_ne_zero.mpr hθ)).2

private theorem large_lintegral (T : Mechanism.Parameters) (θ : Time) :
    (∫⁻ z in Ici (1 : Time), ENNReal.ofReal (B θ z) ∂T.jumps) = ENNReal.ofReal (L T θ) := by
  exact (ofReal_integral_eq_lintegral_ofReal
    ((Kyprianou.Ch10.Grey.branching_slope_splits_at_one T).2.2 θ)
    (Eventually.of_forall fun z => B_nonnegative θ z)).symm

/-- A real-valued right slope at the origin exists exactly when the
large jumps have a finite first moment. -/
theorem solution (T : Mechanism.Parameters) :
    ((∃ r : ℝ, HasRightSlope (Mechanism.psi T) (r : EReal)) ↔
      FiniteLargeJumpFirstMoment T) := by
  constructor
  · rintro ⟨r,hr⟩
    have hD : Tendsto (D T) (nhdsWithin (0 : Time) (Ioi 0)) (nhds r) := by
      apply EReal.tendsto_coe.mp
      simpa only [HasRightSlope,D,EReal.coe_div,EReal.coe_sub] using hr
    have hef : (fun θ => Q T θ - D T θ) =ᶠ[nhdsWithin (0 : Time) (Ioi 0)] L T := by
      filter_upwards [split_eventually T] with θ h
      rw [h]; ring
    have hL := ((small_tendsto T).sub hD).congr' hef
    have hreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
    have hfatou := lintegral_liminf_le
      (μ := T.jumps.restrict (Ici (1 : Time)))
      (u := nhdsWithin (0 : Time) (Ioi 0)) (fun θ => (hmeasB θ).ennreal_ofReal)
    have heq (z : Time) :
        liminf (fun θ : Time => ENNReal.ofReal (B θ z)) (nhdsWithin (0 : Time) (Ioi 0)) =
          (z : Mass) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).2.2
      simpa [B,Function.comp_def] using h.liminf_eq
    simp_rw [heq,large_lintegral T] at hfatou
    change Tendsto (fun i : Time => ENNReal.ofReal (L T i)) _ _ at hreal
    rw [hreal.liminf_eq] at hfatou
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  · intro h
    have hint : IntegrableOn (fun z : Time => (z : ℝ)) (Ici 1) T.jumps := by
      apply (lintegral_ofReal_ne_top_iff_integrable NNReal.continuous_coe.measurable.aestronglyMeasurable
        (Eventually.of_forall fun z : Time => z.coe_nonneg)).mp
      simpa using h.ne
    let v := ∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps
    have hL : Tendsto (L T) (nhdsWithin (0 : Time) (Ioi 0)) (nhds v) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun z : Time => (z : ℝ))
      · exact Eventually.of_forall fun θ => (hmeasB θ).aestronglyMeasurable
      · exact Eventually.of_forall fun θ => Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs,abs_of_nonneg (B_nonnegative θ z)]
          exact B_le_z θ z
      · exact hint
      · exact Eventually.of_forall fun z => (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).2.2
    have hD := ((small_tendsto T).sub hL).congr' (split_eventually T).symm
    refine ⟨-T.drift - v, ?_⟩
    have hE := EReal.tendsto_coe.mpr hD
    simpa only [HasRightSlope,D,EReal.coe_sub,EReal.coe_div] using hE
