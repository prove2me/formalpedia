-- Prove2me | solution 1 for TestableSanitization.Robust.lemma_38
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:05:02.470101+00:00
-- url     : https://prove2.me/submissions/f312a919-65e2-49cd-9dcf-59720008a48d

import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary

open MeasureTheory
open Metric Set
open TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (_hs : 0 < s) (e : Pt d) (he : ‖e‖ = 1) :
    ∫ w, (inner ℝ w e) ^ 2 ∂(ballLaw 0 s) = s ^ 2 / ((d : ℝ) + 2) ∧
      s ^ 2 / ((d : ℝ) + 2) ≤ s ^ 2 / d ∧
      ∀ t : ℝ, 0 < t →
        ballLaw 0 s {w | t < inner ℝ w e} ≤ ENNReal.ofReal (s ^ 2 / (2 * d * t ^ 2)) := by


  let : NeZero d := ⟨by omega⟩
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  let B := closedBall (0 : Pt d) 1
  let V : Measure (Pt d) := volume.restrict B
  have rot (R : Pt d ≃ₗᵢ[ℝ] Pt d) : MeasurePreserving R (U d) (U d) := by
    have h := R.measurePreserving.restrict_preimage (s := B) measurableSet_closedBall
    have hp : R ⁻¹' B = B := by ext z; simp [B,mem_closedBall]
    rw [hp] at h
    exact h.smul_measure ((volume B)⁻¹)
  have integ (g : Pt d → ℝ) (hg : Continuous g) : Integrable g (U d) :=
    (show Integrable g V from hg.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).smul_measure (by
        exact ENNReal.inv_ne_top.mpr (measure_closedBall_pos volume _ one_pos).ne')
  have rad : (∫ z, ‖z‖ ^ 2 ∂U d) = (d : ℝ) / (d + 2) := by
    let g := (Iic (1:ℝ)).indicator (fun r => r^2)
    have hi : (∫ r in Ioi (0:ℝ), r^(d-1) • g r) = 1 / ((d:ℝ)+2) := by
      have hfun : (fun r : ℝ => r^(d-1) • g r) = (Iic (1:ℝ)).indicator (fun r => r^(d+1)) := by
        ext r
        by_cases h : r ≤ 1
        · simp [g,indicator_of_mem,h,← pow_add,show d-1+2 = d+1 by omega]
        · simp [g,h]
      rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp
      ring
    have hx := integral_fun_norm_addHaar (volume : Measure (Pt d)) g
    have hf : (fun z : Pt d => g ‖z‖) = B.indicator (fun z => ‖z‖^2) := by
      ext z
      simp [g,B,Set.indicator,mem_closedBall]
    rw [hf,integral_indicator measurableSet_closedBall,show Module.finrank ℝ (Pt d) = d by simp [Pt],hi] at hx
    have hv : volume B = volume (ball (0 : Pt d) 1) := by
      simp [B,Measure.addHaar_closedBall volume _ zero_le_one]
    have hvp : 0 < (volume B).toReal := ENNReal.toReal_pos
      (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne
    unfold U RegretBandits.Nonlinear.uniformBall
    rw [integral_smul_measure,hx,ENNReal.toReal_inv,measureReal_def,← hv,nsmul_eq_mul,smul_eq_mul,smul_eq_mul]
    change (volume B).toReal⁻¹ * _ = _
    field_simp
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have eqi (i : Fin d) :
      (∫ z, (inner ℝ z (b i))^2 ∂U d) = ∫ z, (inner ℝ z e)^2 ∂U d := by
    let R := Submodule.reflection (ℝ ∙ (b i - e))ᗮ
    have hr : R (b i) = e := Submodule.reflection_sub ((b.norm_eq_one i).trans he.symm)
    conv_rhs => rw [← (rot R).map_eq]
    rw [integral_map (rot R).measurable.aemeasurable (by fun_prop)]
    simp only [← hr,R.inner_map_map]
  have moment : (∫ z, (inner ℝ z e)^2 ∂U d) = 1 / ((d:ℝ)+2) := by
    have hu : (fun z : Pt d => ‖z‖^2) = fun z => ∑ i, (inner ℝ z (b i))^2 := by
      ext z
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm z] using (b.sum_sq_norm_inner_right z).symm
    rw [hu,integral_finsetSum _ (fun i _ => integ _ (by fun_prop))] at rad
    simp only [eqi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rad
    apply mul_left_cancel₀ hd0.ne'
    rw [rad]
    ring
  let p := fun z : Pt d => inner ℝ (s • z) e
  have mp : (∫ z, (p z)^2 ∂U d) = s^2 / ((d:ℝ)+2) := by
    simp only [p,real_inner_smul_left,mul_pow,integral_const_mul,moment]
    ring
  have hbound : s^2 / ((d:ℝ)+2) ≤ s^2 / d :=
    div_le_div_of_nonneg_left (sq_nonneg _) hd0 (by linarith)
  refine ⟨?_,hbound,?_⟩
  · unfold ballLaw
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa only [zero_add] using mp
  intro t ht
  let A := {z : Pt d | t < p z}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (by unfold p; fun_prop)
  let R := Submodule.reflection (ℝ ∙ (e - -e))ᗮ
  have hr : R e = -e := Submodule.reflection_sub (norm_neg e).symm
  have hneg (z : Pt d) : p (R z) = -p z := by
    have h := R.inner_map_map (s • z) e
    rw [map_smul,hr,inner_neg_right] at h
    unfold p
    exact neg_eq_iff_eq_neg.mp h
  have hm' := (rot R).measurable hm
  have heq : U d (R ⁻¹' A) = U d A := (rot R).measure_preimage hm.nullMeasurableSet
  have ha := (integrable_const (μ := U d) (t^2)).indicator hm
  have hb := (integrable_const (μ := U d) (t^2)).indicator hm'
  have hle : (∫ z, A.indicator (fun _ => t^2) z + (R ⁻¹' A).indicator (fun _ => t^2) z ∂U d)
      ≤ ∫ z, (p z)^2 ∂U d := by
    apply integral_mono (ha.add hb) (integ _ (by unfold p; fun_prop))
    intro z
    simp only [Pi.add_apply,Set.indicator,Set.mem_preimage,A,mem_ofPred_eq,hneg]
    split_ifs <;> nlinarith [sq_nonneg (p z)]
  rw [integral_add ha hb, integral_indicator_const _ hm, integral_indicator_const _ hm',
    measureReal_def,measureReal_def,heq,smul_eq_mul,mp] at hle
  unfold ballLaw
  rw [Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  simp only [Set.preimage_ofPred_eq,zero_add]
  change U d A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (U d) A)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  have hh := (le_div_iff₀ hd0).mp (hle.trans hbound)
  linarith
