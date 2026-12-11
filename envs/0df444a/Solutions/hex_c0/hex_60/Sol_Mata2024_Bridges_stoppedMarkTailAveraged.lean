-- Prove2me | solution 1 for Mata2024.Bridges.stoppedMarkTailAveraged
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:33.737318+00:00
-- url     : https://prove2.me/submissions/d63fda72-185e-49dc-bebe-e7d399e10afb

import Theorems.hex_da.hex_36.Thm_Mata2024_Bridges_firstPoissonJumpSignedOccupation
import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Theorems.hex_d6.hex_3f.Thm_Noba2021_Bridges_exponentialArrivalIsDiffuse
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r b e C : ℝ) (hq : 0 < q) (hr : 0 < r) (hC : 0 ≤ C)
    (F : Ω×ℝ≥0→ℝ) (hF : Measurable F) (T : Ω→ℝ≥0∞) (hT : Measurable T)
    (H : ℝ→ℝ) (hmH : Measurable H) (hB : ∀ z,‖H z‖≤C) :
    (∫ p : Ω×(ℝ×ℝ), if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then
       Real.exp (-q*p.2.1)*H (min b (F (p.1,p.2.1.toNNReal)+e*p.2.2)) else 0
       ∂P.prod ((expMeasure r).prod μ)) =
      r*(∫ ω, ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < T ω then
        Real.exp (-(q+r)*t)*(∫ z,H (min b (F (ω,t.toNNReal)+e*z)) ∂μ) else 0 ∂volume ∂P) := by
  let ρ := expMeasure r
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_expMeasure hr
  letI : NullSingletonClass ρ := Noba2021.Bridges.exponentialArrivalIsDiffuse r
  let S (ω : Ω) : Set ℝ := {t | (t.toNNReal:ℝ≥0∞) < T ω}
  let K (ω : Ω) (t z : ℝ) := H (min b (F (ω,t.toNNReal)+e*z))
  let J (p : Ω×(ℝ×ℝ)) :=
    (S p.1 ∩ Ici (0:ℝ)).indicator (fun s => Real.exp (-q*s)*K p.1 s p.2.2) p.2.1
  have sm (ω : Ω) : MeasurableSet (S ω) := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const
  have jm : Measurable J := by
    have hh : MeasurableSet {p : Ω×(ℝ×ℝ) | p.2.1∈S p.1∩Ici (0:ℝ)} :=
      (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp (measurable_fst.comp measurable_snd).real_toNNReal)
        (hT.comp measurable_fst)).inter (measurableSet_le measurable_const (measurable_fst.comp measurable_snd))
    have hm : Measurable (fun p : Ω×(ℝ×ℝ) => K p.1 p.2.1 p.2.2) :=
      hmH.comp (measurable_const.min ((hF.comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd).real_toNNReal)).add
        ((measurable_snd.comp measurable_snd).const_mul e)))
    exact Measurable.ite hh (((measurable_fst.comp measurable_snd).const_mul (-q)).exp.mul hm) measurable_const
  have E : ∀ᵐ p ∂P.prod (ρ.prod μ), (0:ℝ) ≤ p.2.1 ∧
      (p.2.1.toNNReal:ℝ≥0∞)≠T p.1 := by
    have ht (ω : Ω) : ∀ᵐ t ∂ρ, 0 ≤ t ∧ (t.toNNReal:ℝ≥0∞)≠T ω := by
      have HP := (Mata2024.Bridges.exponentialRealSurvival r hr).2
      have HA : ∀ᵐ t ∂ρ,t≠((T ω).toNNReal:ℝ) :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
      filter_upwards [HP,HA] with t hp ha
      refine ⟨hp.le,fun h => ha ?_⟩
      calc
        t = (t.toNNReal:ℝ) := (Real.coe_toNNReal _ hp.le).symm
        _ = ((T ω).toNNReal:ℝ) := by
          have he := congrArg ENNReal.toNNReal h
          rw [ENNReal.toNNReal_coe] at he
          exact congrArg NNReal.toReal he
    have HH : MeasurableSet {p : Ω×(ℝ×ℝ) | 0 ≤ p.2.1 ∧ (p.2.1.toNNReal:ℝ≥0∞)≠T p.1} :=
      (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_eq_fun
          (measurable_coe_nnreal_ennreal.comp (measurable_fst.comp measurable_snd).real_toNNReal)
          (hT.comp measurable_fst)).compl)
    rw [Measure.ae_prod_iff_ae_ae HH]
    refine Eventually.of_forall fun ω => ?_
    exact Measure.quasiMeasurePreserving_fst.ae (ht ω)
  have he : ∀ᵐ p ∂P.prod (ρ.prod μ),
      (if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then Real.exp (-q*p.2.1)*K p.1 p.2.1 p.2.2 else 0)=J p := by
    filter_upwards [E] with p ⟨hp,hne⟩
    by_cases h : (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1
    · have h' : p.2.1 ∈ S p.1 ∩ Ici (0:ℝ) := ⟨lt_of_le_of_ne h hne,hp⟩
      simp only [J,if_pos h,indicator_of_mem h']
    · have h' : p.2.1 ∉ S p.1 ∩ Ici (0:ℝ) := fun hu => h (mem_Iio.mp hu.1).le
      simp only [J,if_neg h,indicator_of_notMem h']
  change (∫ p, (if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then Real.exp (-q*p.2.1)*K p.1 p.2.1 p.2.2 else 0)
    ∂P.prod (ρ.prod μ))=_
  rw [integral_congr_ae he]
  have h := Mata2024.Bridges.firstPoissonJumpSignedOccupation P μ q r C hr hq.le hC S sm K
    (fun ω t z => hB _) jm
  refine h.trans ?_
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  change (∫ s in Ici (0:ℝ) ∩ S ω, Real.exp (-(q+r)*s)*∫ z,K ω s z ∂μ) =
    ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < T ω
      then Real.exp (-(q+r)*t)*∫ z,K ω t z ∂μ else 0
  rw [← integral_indicator (measurableSet_Ici.inter (sm ω)),← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  by_cases ht : 0 ≤ t <;> by_cases hs : (t.toNNReal:ℝ≥0∞) < T ω <;>
    simp [S,ht,hs,K]
