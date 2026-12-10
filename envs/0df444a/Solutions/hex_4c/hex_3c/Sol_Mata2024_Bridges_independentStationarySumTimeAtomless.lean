-- Prove2me | solution 1 for Mata2024.Bridges.independentStationarySumTimeAtomless
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:59:21.163569+00:00
-- url     : https://prove2.me/submissions/f808fd7d-73f1-4a6f-8d0d-682c6ee95756

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [SFinite μ]
    (X Y : Ω×T→ℝ) (hmX : Measurable X) (hmY : Measurable Y)
    (J : Measure ℝ) [IsProbabilityMeasure J]
    (hJ : ∀ t, P.map (fun ω => Y (ω,t))=J)
    (hI : ∀ t, (fun ω => X (ω,t)) ⟂ᵢ[P] (fun ω => Y (ω,t)))
    (hX : ∀ a : ℝ, ∀ᵐ t ∂μ, P {ω | X (ω,t)=a}=0) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, X (ω,t)+Y (ω,t)≠a := by
  let S : Set (Ω×T) := {z | X z+Y z=a}
  let C : Set (ℝ×ℝ) := {z | z.1+z.2=a}
  have hmS : MeasurableSet S := measurableSet_eq_fun (hmX.add hmY) measurable_const
  have hmC : MeasurableSet C := measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have h (t : T) : P ((fun ω => (ω,t)) ⁻¹' S) =
      ∫⁻ y,P {ω | X (ω,t)=a-y} ∂J := by
    let A (ω : Ω) := X (ω,t)
    let B (ω : Ω) := Y (ω,t)
    have hmA : Measurable A := hmX.comp (measurable_id.prodMk measurable_const)
    have hmB : Measurable B := hmY.comp (measurable_id.prodMk measurable_const)
    have hAB : P.map (fun ω => (A ω,B ω)) = (P.map A).prod J := by
      exact ((hI t).map_prod_eq_prod_map_map hmA.aemeasurable hmB.aemeasurable).trans
        (congrArg ((P.map A).prod) (hJ t))
    calc
      _ = (P.map (fun ω => (A ω,B ω))) C :=
        (Measure.map_apply (hmA.prodMk hmB) hmC).symm
      _ = _ := by
        rw [hAB,Measure.prod_apply_symm hmC]
        refine lintegral_congr (fun y => ?_)
        have hm : MeasurableSet ((fun x => (x,y)) ⁻¹' C) :=
          hmC.preimage (measurable_id.prodMk measurable_const)
        rw [Measure.map_apply hmA hm]
        congr 1
        ext ω
        change A ω+y=a ↔ A ω=a-y
        constructor <;> intro H <;> linarith
  let Q : Set (Ω×T×ℝ) := {z | X (z.1,z.2.1)=a-z.2.2}
  have hmQ : MeasurableSet Q := measurableSet_eq_fun
    (hmX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_const.sub (measurable_snd.comp measurable_snd))
  have hmK : Measurable (fun z : T×ℝ => P {ω | X (ω,z.1)=a-z.2}) :=
    measurable_measure_prodMk_right (μ:=P) hmQ
  have hz : (P.prod μ) S=0 := by
    rw [Measure.prod_apply_symm hmS]
    simp_rw [h]
    rw [lintegral_lintegral_swap (μ:=μ) (ν:=J)
      (f:=fun t y => P {ω | X (ω,t)=a-y}) hmK.aemeasurable]
    have H (y : ℝ) : (∫⁻ t,P {ω | X (ω,t)=a-y} ∂μ)=0 :=
      (lintegral_congr_ae (hX (a-y))).trans lintegral_zero
    simp_rw [H,lintegral_zero]
  have hae : ∀ᵐ z ∂P.prod μ,z∉S := measure_eq_zero_iff_ae_notMem.mp hz
  exact (Measure.ae_prod_iff_ae_ae hmS.compl).mp hae
