-- Prove2me | solution 1 for KLP2012.Bridges.triangularCausalFubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:07.634651+00:00
-- url     : https://prove2.me/submissions/92e65322-2788-4660-83e8-5e46cf06ec79

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (F J : ℝ → ℝ) (x : ℝ) (hx : 0≤x)
    (hF : Measurable F) (hJ : Measurable J)
    (iF : IntegrableOn F (Ioc 0 x)) (iJ : IntegrableOn J (Ioc 0 x)) :
    (∫ s in Ioc (0:ℝ) x,F s*(∫ t in Ioc (0:ℝ) (x-s),J t)) =
      ∫ t in Ioc (0:ℝ) x,J t*(∫ s in Ioc (0:ℝ) (x-t),F s) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 x)
  let A : Set (ℝ × ℝ) := {p | p.1+p.2≤x}
  let E := A.indicator (fun p=>F p.1*J p.2)
  have hA : MeasurableSet A := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hE : Integrable E (μ.prod μ) := (iF.mul_prod iJ).indicator hA
  have hCut (s : ℝ) (hs : s∈Ioc (0:ℝ) x) :
      {t : ℝ | s+t≤x} ∩ Ioc 0 x = Ioc 0 (x-s) := by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioc]
    constructor
    · rintro ⟨H,ht,_⟩
      exact ⟨ht,by linarith⟩
    · rintro ⟨ht,htt⟩
      exact ⟨by linarith,ht,by linarith [hs.1]⟩
  have h1 : (fun s=>∫ t,E (s,t) ∂μ) =ᵐ[μ] fun s=>F s*(∫ t in Ioc (0:ℝ) (x-s),J t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with s hs
    have hA' : MeasurableSet {t : ℝ | s+t≤x} :=
      measurableSet_le (measurable_const.add measurable_id) measurable_const
    have eq : (fun t=>E (s,t))={t : ℝ | s+t≤x}.indicator (fun t=>F s*J t) := by
      funext t
      by_cases H : s+t≤x <;> simp [E,A,H]
    rw [eq,integral_indicator hA',Measure.restrict_restrict hA',hCut s hs,integral_const_mul]
  have h2 : (fun t=>∫ s,E (s,t) ∂μ) =ᵐ[μ] fun t=>J t*(∫ s in Ioc (0:ℝ) (x-t),F s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with t ht
    have hA' : MeasurableSet {s : ℝ | t+s≤x} :=
      measurableSet_le (measurable_const.add measurable_id) measurable_const
    have eq : (fun s=>E (s,t))={s : ℝ | t+s≤x}.indicator (fun s=>J t*F s) := by
      funext s
      by_cases H : t+s≤x <;> simp [E,A,H,add_comm s t,mul_comm]
    rw [eq,integral_indicator hA',Measure.restrict_restrict hA',hCut t ht,integral_const_mul]
  rw [← integral_congr_ae h1,← integral_congr_ae h2,integral_integral_swap (f := fun s t => E (s,t)) hE]
