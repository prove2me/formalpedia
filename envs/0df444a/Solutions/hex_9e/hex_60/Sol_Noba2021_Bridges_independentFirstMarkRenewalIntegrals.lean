-- Prove2me | solution 1 for Noba2021.Bridges.independentFirstMarkRenewalIntegrals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:42:21.903591+00:00
-- url     : https://prove2.me/submissions/d9990bcb-349a-4cc4-8984-7d604bf745e4

import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_08.hex_80.Thm_Noba2021_Bridges_firstMarkCoreExitExpectation
import Theorems.hex_bf.hex_52.Thm_Noba2021_Bridges_firstPoissonJumpPreExitOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r : ℝ) (hq : 0<q) (hr : 0<r)
    (U D : Ω → WithTop ℝ≥0) (hU : Measurable U) (hD : Measurable D)
    (S : Ω → Set ℝ) (hS : ∀ ω, MeasurableSet (S ω))
    (H : Ω → ℝ → ℝ → ℝ) (hH : ∀ ω s z,H ω s z∈Icc (0:ℝ) 1)
    (hm : Measurable (fun p : Ω×(ℝ×ℝ) =>
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1)) :
    let M₀ (p : Ω×(ℝ×ℝ)) := if U p.1<D p.1 ∧ U p.1≠⊤ ∧ (↑((U p.1).untopD 0):ℝ)<p.2.1
      then disc q (U p.1) else 0
    let M₁ (p : Ω×(ℝ×ℝ)) := (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
    (∫ p,M₀ p+M₁ p ∂(P.prod ((expMeasure r).prod μ))) =
      (∫ ω,if U ω<D ω then disc (q+r) (U ω) else 0 ∂P) +
      r*(∫ ω, ∫ s in Ici (0:ℝ)∩S ω,
        Real.exp (-(q+r)*s)*(∫ z,H ω s z ∂μ) ∂(volume : Measure ℝ) ∂P) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let f (p : Ω×ℝ) := if U p.1<D p.1 ∧ U p.1≠⊤ ∧ (↑((U p.1).untopD 0):ℝ)<p.2
    then disc q (U p.1) else 0
  let G (p : Ω×(ℝ×ℝ)) := (p.1,p.2.1)
  let M₁ (p : Ω×(ℝ×ℝ)) := (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
  let N := P.prod ((expMeasure r).prod μ)
  have hG : Measurable G := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hf : Measurable f := by
    have hu : Measurable (fun ω => (↑((U ω).untopD 0):ℝ)) :=
      measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD _).comp hU)
    exact Measurable.ite
      ((measurableSet_lt (hU.comp measurable_fst) (hD.comp measurable_fst)).inter
        ((hU (measurableSet_singleton (⊤:WithTop ℝ≥0))).compl.preimage measurable_fst |>.inter
          (measurableSet_lt (hu.comp measurable_fst) measurable_snd)))
      (((Noba2021.Bridges.discountContinuous q hq).measurable.comp hU).comp measurable_fst)
      measurable_const
  have hb (p : Ω×ℝ) : ‖f p‖≤1 := by
    unfold f
    split_ifs
    · have h := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 (U p.1)
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
    · norm_num
  have hd (p : Ω×(ℝ×ℝ)) : ‖M₁ p‖≤1 := by
    by_cases h : p.2.1∈S p.1∩Ici 0
    · unfold M₁
      rw [indicator_of_mem h,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH _ _ _).1)]
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) h.2))
        (hH _ _ _).1 (hH _ _ _).2
    · simp [M₁,h]
  have hGmap : N.map G=P.prod (expMeasure r) := by
    have H := Measure.map_prod_map P ((expMeasure r).prod μ) measurable_id measurable_fst
    change (P.map id).prod ((expMeasure r).prod μ).fst=N.map G at H
    rw [Measure.map_id,Measure.fst_prod] at H
    exact H.symm
  have hfI : Integrable (fun p => f (G p)) N :=
    Integrable.of_bound (hf.comp hG).aestronglyMeasurable 1 (Eventually.of_forall (fun p => hb (G p)))
  have hmI : Integrable M₁ N := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hd)
  change (∫ p,f (G p)+M₁ p ∂N)=_
  rw [integral_add hfI hmI]
  have hFM : (∫ p,f (G p) ∂N)=∫ z,f z ∂P.prod (expMeasure r) := by
    have H := integral_map (μ:=N) hG.aemeasurable (f:=f) hf.aestronglyMeasurable
    rw [hGmap] at H
    exact H.symm
  rw [hFM]
  exact congrArg₂ (·+·)
    (Noba2021.Bridges.firstMarkCoreExitExpectation P q r hq hr U D hU hD)
    (Noba2021.Bridges.firstPoissonJumpPreExitOccupation P μ q r hr hq.le S hS H hH hm)
