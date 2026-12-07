-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.equal_live_joint_law_and_prefix_complete_cemetery
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:27:44.751202+00:00
-- url     : https://prove2.me/submissions/a4573437-2439-4568-84dd-d4ce2626baa8

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω ξ T E : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace T] [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → T) (X' : ξ → T) (Y : Ω → E) (Y' : ξ → E)
    (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y) (hY' : Measurable Y')
    (c : E) (hPrefix : Measure.map X P = Measure.map X' Q)
    (hLive :
      Measure.map (fun w => (X w,Y w)) (P.restrict (Y ⁻¹' {c}ᶜ)) =
        Measure.map (fun w => (X' w,Y' w)) (Q.restrict (Y' ⁻¹' {c}ᶜ))) :
    Measure.map (fun w => (X w,Y w)) P = Measure.map (fun w => (X' w,Y' w)) Q := by
  let L := fun w => (X w,Y w)
  let R := fun w => (X' w,Y' w)
  have hL : Measurable L := hX.prodMk hY
  have hR : Measurable R := hX'.prodMk hY'
  have absent (B : Set T) (C : Set E) (hB : MeasurableSet B) (hC : MeasurableSet C)
      (hc : c ∉ C) : P (L ⁻¹' (B ×ˢ C)) = Q (R ⁻¹' (B ×ˢ C)) := by
    have H := congrArg (fun M : Measure (T × E) => M (B ×ˢ C)) hLive
    rw [Measure.map_apply hL (hB.prod hC), Measure.map_apply hR (hB.prod hC),
      Measure.restrict_apply (hL (hB.prod hC)), Measure.restrict_apply (hR (hB.prod hC)),
      inter_eq_left.mpr, inter_eq_left.mpr] at H
    · exact H
    all_goals
      intro w hw hh
      exact hc ((mem_singleton_iff.mp hh) ▸ hw.2)
  apply Measure.ext_prod
  intro B C hB hC
  rw [Measure.map_apply hL (hB.prod hC), Measure.map_apply hR (hB.prod hC)]
  by_cases hc : c ∈ C
  · have H := congrArg (fun M : Measure T => M B) hPrefix
    rw [Measure.map_apply hX hB, Measure.map_apply hX' hB] at H
    have hdiff : P (L ⁻¹' (B ×ˢ Cᶜ)) = Q (R ⁻¹' (B ×ˢ Cᶜ)) :=
      absent B Cᶜ hB hC.compl (by simpa)
    have split {A : Type} (f : A → T) (g : A → E) :
        f ⁻¹' B \ ((fun w => (f w,g w)) ⁻¹' (B ×ˢ Cᶜ)) =
          (fun w => (f w,g w)) ⁻¹' (B ×ˢ C) := by
      ext w
      simp only [mem_sdiff,mem_preimage,mem_prod,mem_compl_iff]
      tauto
    have hp : L ⁻¹' (B ×ˢ Cᶜ) ⊆ X ⁻¹' B := fun _ hw => hw.1
    have hq : R ⁻¹' (B ×ˢ Cᶜ) ⊆ X' ⁻¹' B := fun _ hw => hw.1
    change P (L ⁻¹' (B ×ˢ C)) = Q (R ⁻¹' (B ×ˢ C))
    calc
      _ = P (X ⁻¹' B) - P (L ⁻¹' (B ×ˢ Cᶜ)) := by
        exact (congrArg P (split X Y)).symm.trans
          (measure_sdiff hp (hL (hB.prod hC.compl)).nullMeasurableSet (measure_ne_top P _))
      _ = Q (X' ⁻¹' B) - Q (R ⁻¹' (B ×ˢ Cᶜ)) := by rw [H,hdiff]
      _ = _ := by
        exact (measure_sdiff hq (hR (hB.prod hC.compl)).nullMeasurableSet (measure_ne_top Q _)).symm.trans
          (congrArg Q (split X' Y'))
  · exact absent B C hB hC hc
