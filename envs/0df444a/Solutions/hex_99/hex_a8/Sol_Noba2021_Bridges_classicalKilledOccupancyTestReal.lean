-- Prove2me | solution 1 for Noba2021.Bridges.classicalKilledOccupancyTestReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:41:00.592703+00:00
-- url     : https://prove2.me/submissions/c2cfd0c3-602e-4b7e-971d-a580a51d6843

import Theorems.hex_02.hex_1b.Thm_Noba2021_Bridges_classicalKilledOccupancyTestENN
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (a q : ℝ) (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ)
    (U : Measure ℝ) (hU : IsIntervalKilledResolvent P X q a U)
    (hK : U=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hK₀ : ∀ y∈Ioo 0 a, 0 ≤ killedIntervalDensity W a x y)
    (hT : Measurable (fun ω => (min (tauMinus X 0 ω) (tauPlus X a ω):ℝ≥0∞)))
    (H : ℝ → ℝ) (hH : Measurable H) (hH₀ : ∀ y, 0 ≤ H y)
    (hH₁ : ∀ y,H y ≤ 1) (hq : 0<q) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
      then Real.exp (-q*t)*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) =
    ∫ y in Ioo (0:ℝ) a, killedIntervalDensity W a x y*H y ∂volume := by
  let T (ω : Ω) : ℝ≥0∞ := min (tauMinus X 0 ω) (tauPlus X a ω)
  let f (p : Ω×ℝ) : ℝ :=
    if (Real.toNNReal p.2:ℝ≥0∞)<T p.1 then Real.exp (-q*p.2)*H (X (Real.toNNReal p.2) p.1) else 0
  have hf : Measurable f := by
    refine Measurable.ite (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp (measurable_snd.real_toNNReal)) (hT.comp measurable_fst)) ?_ measurable_const
    have Hm := hH.comp (hX.comp ((measurable_snd.real_toNNReal).prodMk measurable_fst))
    exact (by fun_prop : Measurable (fun p : Ω×ℝ => Real.exp (-q*p.2))).mul Hm
  have hf₀ (p : Ω×ℝ) : 0 ≤ f p := by
    unfold f
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hH₀ _)
    · exact le_rfl
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let E (ω : Ω) := ∫⁻ t, ENNReal.ofReal (f (ω,t)) ∂m
  have hE : Measurable E := hf.ennreal_ofReal.lintegral_prod_right'
  have hu (ω : Ω) : (∫ t,f (ω,t) ∂m)=(E ω).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun t => hf₀ (ω,t)))
      ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have he (ω : Ω) (t : ℝ) : ENNReal.ofReal (f (ω,t)) =
      if (Real.toNNReal t:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
      then ENNReal.ofReal (Real.exp (-q*t))*ENNReal.ofReal (H (X (Real.toNNReal t) ω)) else 0 := by
    by_cases h : (Real.toNNReal t:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
    · have h' : (Real.toNNReal t:ℝ≥0∞)<T ω := h
      rw [if_pos h]
      change ENNReal.ofReal (if (Real.toNNReal t:ℝ≥0∞)<T ω then _ else 0)=_
      rw [if_pos h',ENNReal.ofReal_mul (Real.exp_pos _).le]
    · have h' : ¬ (Real.toNNReal t:ℝ≥0∞)<T ω := h
      rw [if_neg h]
      change ENNReal.ofReal (if (Real.toNNReal t:ℝ≥0∞)<T ω then _ else 0)=_
      rw [if_neg h',ENNReal.ofReal_zero]
  have h := Noba2021.Bridges.classicalKilledOccupancyTestENN P X hX a q W hW x U hU hK hT
    (fun y => ENNReal.ofReal (H y)) hH.ennreal_ofReal
  change _=(∫⁻ y in Ioo (0:ℝ) a, ENNReal.ofReal (killedIntervalDensity W a x y)*ENNReal.ofReal (H y) ∂volume) at h
  simp_rw [← he] at h
  have hB (y : ℝ) (hy : y∈Ioo 0 a) :
      ENNReal.ofReal (killedIntervalDensity W a x y)*ENNReal.ofReal (H y)=
        ENNReal.ofReal (killedIntervalDensity W a x y*H y) :=
    (ENNReal.ofReal_mul (hK₀ y hy)).symm
  have hK' : Measurable (fun y => killedIntervalDensity W a x y*H y) :=
    (by unfold killedIntervalDensity; fun_prop : Measurable (killedIntervalDensity W a x)).mul hH
  let F' (y : ℝ) := killedIntervalDensity W a x y*H y
  have hE' : ∀ᵐ ω ∂P, E ω ≠ ⊤ := by
    refine Eventually.of_forall fun ω => ?_
    have hDom : Integrable (fun t : ℝ => Real.exp (-q*t)) m := by
      change IntegrableOn (fun t : ℝ => Real.exp (-q*t)) (Ici (0:ℝ)) volume
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)
    have hb : ∀ᵐ t ∂m, ‖f (ω,t)‖ ≤ Real.exp (-q*t) := by
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (hf₀ (ω,t))]
      unfold f
      split_ifs
      · exact mul_le_of_le_one_right (Real.exp_pos _).le (hH₁ _)
      · exact (Real.exp_pos _).le
    have hI := hDom.mono' ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) hb
    rw [show E ω = ENNReal.ofReal (∫ t,f (ω,t) ∂m) from
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun t => hf₀ (ω,t)))).symm]
    exact ENNReal.ofReal_ne_top
  have Hf (ω : Ω) : (∫ t in Ici (0:ℝ),
        if (Real.toNNReal t:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
        then Real.exp (-q*t)*H (X (Real.toNNReal t) ω) else 0 ∂volume)=(∫ t,f (ω,t) ∂m) := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun t => ?_)
    change (if (t.toNNReal:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
      then Real.exp (-q*t)*H (X t.toNNReal ω) else 0) = f (ω,t)
    by_cases h : (t.toNNReal:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
    · have h' : (t.toNNReal:ℝ≥0∞)<T ω := h
      rw [if_pos h]
      exact (if_pos h').symm
    · have h' : ¬(t.toNNReal:ℝ≥0∞)<T ω := h
      rw [if_neg h]
      exact (if_neg h').symm
  simp_rw [Hf]
  simp_rw [hu]
  rw [integral_toReal hE.aemeasurable (hE'.mono (fun ω ho => lt_top_iff_ne_top.mpr ho)),h]
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo).mono
      (fun y hy => mul_nonneg (hK₀ y hy) (hH₀ y))) hK'.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  exact ((ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo).mono hB)
