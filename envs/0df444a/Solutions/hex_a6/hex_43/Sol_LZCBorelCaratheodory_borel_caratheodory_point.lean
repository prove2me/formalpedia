-- Prove2me | solution 1 for LZCBorelCaratheodory.borel_caratheodory_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:32.957317+00:00
-- url     : https://prove2.me/submissions/deb8b8f0-12ed-4881-8da3-1cf893a0e50c

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Theorems.hex_7c.hex_f9.Thm_LZCBorelCaratheodory_real_part_le_boundaryRealSup_closedBall
import Theorems.hex_dc.hex_c0.Thm_LZCBorelCaratheodory_mobius_zero
import Theorems.hex_9c.hex_41.Thm_LZCBorelCaratheodory_mobius_maps_to_unit_ball
import Theorems.hex_30.hex_d8.Thm_LZCBorelCaratheodory_mobius_differentiable
import Theorems.hex_32.hex_aa.Thm_LZCBorelCaratheodory_div_one_sub_mono
import Theorems.hex_de.hex_a6.Thm_LZCBorelCaratheodory_BallToUnitBall_schwarz_bound
import Theorems.hex_c6.hex_22.Thm_LZCBorelCaratheodory_mobius_inversion_bound

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (g : ℂ → ℂ) (R r : ℝ)
    (h_R : 0 < R) (h_r : r < R)
    (h_holo : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ g z)
    (h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re}) :
    ∀ z : ℂ, ‖z‖ ≤ r →
      ‖g z‖ ≤
        (2 * r / (R - r)) *
          (boundaryRealSup g R - (g 0).re) + ‖g 0‖ := by
  intro z hz
  -- Define the boundary supremum
  set A : ℝ := boundaryRealSup g R with hA_def
  -- Step 1: Show Re(g(w)) ≤ A for all ‖w‖ ≤ R via maximum modulus principle
  have re_le_A : ∀ w : ℂ, ‖w‖ ≤ R → (g w).re ≤ A := by
    intro w hw
    exact real_part_le_boundaryRealSup_closedBall g R h_R h_holo h_bdd hw
  -- Step 2: For any ε > 0, construct auxiliary map h_ε
  have main_eps : ∀ ε > 0,
      ‖g z‖ ≤ (2 * r / (R - r)) * (A - (g 0).re + ε) + ‖g 0‖ := by
    intro ε hε
    -- Define a := A - Re g(0) + ε > 0
    set a : ℝ := A - (g 0).re + ε with ha_def
    have ha_pos : 0 < a := by
      have h_g0_le_A : (g 0).re ≤ A := re_le_A 0 (by simp [h_R.le] : ‖(0:ℂ)‖ ≤ R)
      linarith
    -- **Bundle the function as a BallToUnitBall to avoid unfolding**
    -- Define v(w) = g(w) - g(0) and hεf = mobius a ∘ v
    let v : ℂ → ℂ := fun w => g w - g 0
    -- Construct hεf as a bundled BallToUnitBall structure
    let hεf : BallToUnitBall R := {
      toFun := mobius a ∘ v

      maps_to := by
        intro w hw
        simp only [Metric.mem_ball, dist_zero_right] at hw
        simp only [Metric.mem_closedBall, dist_zero_right, Function.comp_def]
        apply le_of_lt
        apply mobius_maps_to_unit_ball a ha_pos
        change (g w - g 0).re < a
        have hw_le : ‖w‖ ≤ R := le_of_lt hw
        have : (g w).re ≤ A := re_le_A w hw_le
        calc (g w - g 0).re
            = (g w).re - (g 0).re := by simp [sub_re]
          _ ≤ A - (g 0).re := by linarith
          _ < a := by linarith

      differentiable := by
        intro w hw
        -- v is differentiable
        have h_v_diff : DifferentiableWithinAt ℂ v (Metric.ball 0 R) w := by
          simp only [v]
          apply DifferentiableWithinAt.sub
          · exact (h_holo w (le_of_lt (mem_ball_zero_iff.mp hw))).differentiableWithinAt
          · exact differentiableWithinAt_const (c := g 0)
        -- mobius a is differentiable at v w
        have h_mobius_diff : DifferentiableAt ℂ (mobius a) (v w) := by
          apply mobius_differentiable
          change (2 * a : ℂ) - (g w - g 0) ≠ 0
          intro h_eq
          have hw_le : ‖w‖ ≤ R := le_of_lt (mem_ball_zero_iff.mp hw)
          have : (g w).re ≤ A := re_le_A w hw_le
          have v_re_lt : (g w - g 0).re < a := by
            calc (g w - g 0).re
                = (g w).re - (g 0).re := by simp [sub_re]
              _ ≤ A - (g 0).re := by linarith
              _ < a := by linarith
          have h_re_eq : (2 * a : ℂ).re = (g w - g 0).re := by
            have := congr_arg Complex.re h_eq
            simp [sub_re] at this
            linarith
          have : 2 * a = (g w - g 0).re := by simpa using h_re_eq
          linarith
        -- Compose them
        apply DifferentiableWithinAt.comp (s := Metric.ball 0 R) (t := Set.univ)
        · exact h_mobius_diff.differentiableWithinAt
        · exact h_v_diff
        · intros x _; exact Set.mem_univ _
      maps_zero := by simp [v, mobius_zero]
    }
    have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
      have hz_lt : ‖z‖ < R := lt_of_le_of_lt hz h_r
      simpa [Metric.mem_ball, dist_eq_norm] using hz_lt
    -- **Apply bundled Schwarz lemma - no unfolding needed!**
    have hz_bound : ‖hεf.toFun z‖ ≤ ‖z‖ / R :=
      BallToUnitBall.schwarz_bound hεf hz_mem
    -- **Möbius Transformation Inversion**
    -- We need: ‖g z - g 0‖ ≤ (2*a) * (‖hεf.toFun z‖ / (1 - ‖hεf.toFun z‖))
    -- Since hεf.toFun z = mobius a (v z) where v z = g z - g 0,
    -- we can apply mobius_inversion_bound
    have bound_g_sub : ‖g z - g 0‖ ≤ (2 * a) * (‖hεf.toFun z‖ / (1 - ‖hεf.toFun z‖)) := by
      have v_z_re_lt : (v z).re < a := by
        change (g z - g 0).re < a
        have hz_le : ‖z‖ ≤ R := le_trans hz (le_of_lt h_r)
        have : (g z).re ≤ A := re_le_A z hz_le
        calc (g z - g 0).re
            = (g z).re - (g 0).re := by simp [sub_re]
          _ ≤ A - (g 0).re := by linarith
          _ < a := by linarith
      have v_z_denom_ne_zero : (2 * a : ℂ) - (v z) ≠ 0 := by
        intro h_eq
        have h_re_eq : (2 * a : ℂ).re = (v z).re := by
          have := congr_arg Complex.re h_eq
          simp [sub_re] at this
          linarith
        have : 2 * a = (v z).re := by simpa using h_re_eq
        linarith [v_z_re_lt]
      have v_z_mobius_eq : (v z) / ((2 * a : ℂ) - (v z)) = hεf.toFun z := by
        rfl
      exact
        mobius_inversion_bound
          a ha_pos (v z) v_z_re_lt (hεf.toFun z) v_z_denom_ne_zero v_z_mobius_eq
    -- Substitute the Schwarz bound
    have h_mono_step1 : ‖g z - g 0‖ ≤ (2 * a) * ((‖z‖ / R) / (1 - (‖z‖ / R))) := by
      -- Use monotonicity of x ↦ x/(1-x) and hz_bound
      have h_z_over_R_lt_1 : ‖z‖ / R < 1 := by
        have : ‖z‖ < R := lt_of_le_of_lt hz h_r
        rw [div_lt_one h_R]
        exact this
      -- Monotonicity: if x ≤ y and y < 1, then x/(1-x) ≤ y/(1-y)
      -- For 0 ≤ x ≤ y < 1, the function f(t) = t/(1-t) is increasing
      -- This is a standard result from calculus: f'(t) = 1/(1-t)² > 0
      have mono : ‖hεf.toFun z‖ / (1 - ‖hεf.toFun z‖) ≤ (‖z‖ / R) / (1 - (‖z‖ / R)) := by
        apply div_one_sub_mono
        · exact norm_nonneg _
        · exact h_z_over_R_lt_1
        · exact hz_bound
      calc ‖g z - g 0‖
          ≤ (2 * a) * (‖hεf.toFun z‖ / (1 - ‖hεf.toFun z‖)) := bound_g_sub
        _ ≤ (2 * a) * ((‖z‖ / R) / (1 - (‖z‖ / R))) := by
            gcongr
    -- Use ‖z‖ ≤ r
    have bound_at_r : ‖g z - g 0‖ ≤ (2 * a) * (r / (R - r)) := by
      -- Again use monotonicity: ‖z‖ ≤ r implies (‖z‖/R)/(1-‖z‖/R) ≤ (r/R)/(1-r/R)
      have h_r_over_R_lt_1 : r / R < 1 := by
        rw [div_lt_one h_R]
        exact h_r
      have h_z_over_R_le_r_over_R : ‖z‖ / R ≤ r / R := by
        exact div_le_div_of_nonneg_right hz (le_of_lt h_R)
      -- Simplify (r/R) / (1 - r/R) = r / (R - r)
      have simplify_frac : (r / R) / (1 - r / R) = r / (R - r) := by
        have h_R_ne_zero : R ≠ 0 := ne_of_gt h_R
        have h_R_sub_r_ne_zero : R - r ≠ 0 := by linarith [h_r]
        field_simp
      -- Apply monotonicity again: ‖z‖ ≤ r implies the fractions satisfy the inequality
      -- This is again an application of monotonicity of t ↦ t/(1-t)
      have mono2 : (‖z‖ / R) / (1 - ‖z‖ / R) ≤ (r / R) / (1 - r / R) := by
        apply div_one_sub_mono
        · apply div_nonneg
          · exact norm_nonneg z
          · linarith
        · exact h_r_over_R_lt_1
        · exact h_z_over_R_le_r_over_R
      calc ‖g z - g 0‖
          ≤ (2 * a) * ((‖z‖ / R) / (1 - (‖z‖ / R))) := h_mono_step1
        _ ≤ (2 * a) * ((r / R) / (1 - r / R)) := by
            gcongr
        _ = (2 * a) * (r / (R - r)) := by rw [simplify_frac]
    -- Final triangle inequality
    calc ‖g z‖
        = ‖(g z - g 0) + g 0‖ := by ring_nf
      _ ≤ ‖g z - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ (2 * a) * (r / (R - r)) + ‖g 0‖ := by linarith [bound_at_r]
      _ = (2 * r / (R - r)) * a + ‖g 0‖ := by ring
      _ = (2 * r / (R - r)) * (A - (g 0).re + ε) + ‖g 0‖ := by rw [ha_def]
  -- Handle special case r = 0
  by_cases hr0 : r = 0
  · have hz0 : z = 0 := by
      have : ‖z‖ ≤ 0 := by simpa [hr0] using hz
      exact norm_le_zero_iff.mp this
    simp [hz0, hr0]
  -- Take limit as ε → 0
  have h_main : ‖g z‖ ≤ (2 * r / (R - r)) * (A - (g 0).re) + ‖g 0‖ := by
    -- For any δ > 0, ‖g z‖ ≤ base + δ
    have base_le : ∀ δ > 0, ‖g z‖ ≤ (2 * r / (R - r)) * (A - (g 0).re) + ‖g 0‖ + δ := by
      intro δ hδ
      have cpos : 0 < (2 * r / (R - r)) := by
        have : 0 < R - r := sub_pos.mpr h_r
        have hrpos : 0 < r := by
          have hrle : 0 ≤ r := le_trans (norm_nonneg z) hz
          exact lt_of_le_of_ne hrle (Ne.symm hr0)
        exact div_pos (by linarith) this
      set ε := δ / (2 * r / (R - r)) with hε_def
      have hε : 0 < ε := by
        simpa only [hε_def] using div_pos hδ cpos
      have := main_eps ε hε
      have heq : (2 * r / (R - r)) * (A - (g 0).re + ε) + ‖g 0‖
            = (2 * r / (R - r)) * (A - (g 0).re) + ‖g 0‖ + δ := by
        have h_eps_eq : (2 * r / (R - r)) * ε = δ := by
          rw [hε_def]
          exact mul_div_cancel₀ δ (ne_of_gt cpos)
        calc (2 * r / (R - r)) * (A - (g 0).re + ε) + ‖g 0‖
            = (2 * r / (R - r)) * (A - (g 0).re) + (2 * r / (R - r)) * ε + ‖g 0‖ := by ring
          _ = (2 * r / (R - r)) * (A - (g 0).re) + δ + ‖g 0‖ := by rw [h_eps_eq]
          _ = (2 * r / (R - r)) * (A - (g 0).re) + ‖g 0‖ + δ := by ring
      exact heq ▸ this
    -- Deduce ≤ base from ≤ base + δ for all δ > 0
    refine (le_iff_forall_pos_lt_add).2 fun ε hε => ?_
    have h_base : ‖g z‖ ≤ (2 * r / (R - r)) * (A - (g 0).re) + ‖g 0‖ + ε / 2 :=
      base_le (ε / 2) (by linarith)
    linarith [h_base]
  exact h_main
end LZCBorelCaratheodory
