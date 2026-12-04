-- Prove2me | solution 1 for bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:23:32.022728+00:00
-- url     : https://prove2.me/submissions/0b4165a4-36dd-4658-88df-73dae081ba8d

import Mathlib
import Theorems.hex_13.hex_bd.Thm_Kyprianou_Ch05_exercise54QuadrupleKernelUnfold
open Set Filter MeasureTheory Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (U Pi : Measure (ℝ × ℝ))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (T S : Set ℝ) (hT : MeasurableSet T) (hS : MeasurableSet S) :
    let Ux := (U.restrict (Prod.fst ⁻¹' S)).map Prod.snd
    let Vt := (Pi.restrict (Prod.fst ⁻¹' T)).map Prod.snd
    bivariateQuadrupleKernel U Pi x T S (Icc 0 x) (Ioi y) =
      ∫⁻ h in Icc 0 x, Vt (Ioi (y+x-h)) ∂Ux := by
  classical
  let Ux := (U.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  let Vt := (Pi.restrict (Prod.fst ⁻¹' T)).map Prod.snd
  let A := Icc (0:ℝ) x
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  let C : Set (ℝ × ℝ) := Prod.fst ⁻¹' S
  let F (h : ℝ) := Vt (Ioi (y+x-h))
  have hmF : Measurable F := Monotone.measurable fun h k hk =>
    measure_mono (Ioi_subset_Ioi (by linarith))
  have hB : MeasurableSet B := measurableSet_Icc.preimage measurable_snd
  have hC : MeasurableSet C := hS.preimage measurable_fst
  change _ = (∫⁻ h in A, F h ∂Ux)
  rw [exercise54QuadrupleKernelUnfold,← lintegral_indicator measurableSet_Icc,
    show Ux = (U.restrict C).map Prod.snd from rfl,
    lintegral_map (hmF.indicator measurableSet_Icc) measurable_snd]
  have hEq : (fun p : ℝ × ℝ => A.indicator F p.2) = B.indicator (fun p => F p.2) := by
    funext p
    by_cases hp : p ∈ B
    · have hz : p.2 ∈ A := hp
      rw [indicator_of_mem hz,indicator_of_mem hp]
    · have hz : p.2 ∉ A := hp
      rw [indicator_of_notMem hz,indicator_of_notMem hp]
  rw [hEq,lintegral_indicator hB,Measure.restrict_restrict hB,← lintegral_indicator (hB.inter hC)]
  apply lintegral_congr
  intro p
  let D : Set (ℝ × ℝ) := {z | z.1 ∈ T ∧ y+x-p.2 < z.2}
  have hD : MeasurableSet D := (hT.preimage measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  by_cases hp : p ∈ B ∩ C
  · have hpH : p.2 ∈ Icc (0:ℝ) x := hp.1
    have hpS : p.1 ∈ S := hp.2
    rw [indicator_of_mem hp]
    have he (z : ℝ × ℝ) :
        (z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ Icc (0:ℝ) x ∧ p.2+z.2-x ∈ Ioi y ∧
          p.2 ≤ x ∧ x < p.2+z.2) ↔ z ∈ D := by
      constructor
      · intro hh
        exact ⟨hh.1,by linarith [show y < p.2+z.2-x from hh.2.2.2.1]⟩
      · intro hz
        have hz2 : y+x-p.2 < z.2 := hz.2
        have hLead : y < p.2+z.2-x := by linarith
        have hHeight : x-p.2 ≤ x := by linarith [show 0 ≤ p.2 from hpH.1]
        exact ⟨hz.1,hpS,⟨sub_nonneg.mpr hpH.2,hHeight⟩,
          mem_Ioi.mpr hLead,hpH.2,by linarith⟩
    calc
      _ = ∫⁻ z, D.indicator (fun _ => (1:ENNReal)) z ∂Pi := by
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ D
        · rw [if_pos ((he z).2 hz),indicator_of_mem hz]
        · rw [if_neg (fun h => hz ((he z).1 h)),indicator_of_notMem hz]
      _ = Pi D := lintegral_indicator_one hD
      _ = F p.2 := by
        change _ = ((Pi.restrict (Prod.fst ⁻¹' T)).map Prod.snd) (Ioi (y+x-p.2))
        rw [Measure.map_apply measurable_snd measurableSet_Ioi,
          Measure.restrict_apply (measurableSet_Ioi.preimage measurable_snd)]
        congr 1
        ext z
        constructor
        · exact fun h => ⟨h.2,h.1⟩
        · exact fun h => ⟨h.2,h.1⟩
  · rw [indicator_of_notMem hp]
    have hh (z : ℝ × ℝ) :
        ¬ (z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ Icc (0:ℝ) x ∧ p.2+z.2-x ∈ Ioi y ∧
          p.2 ≤ x ∧ x < p.2+z.2) := by
      intro h
      have hpH : p.2 ∈ A := ⟨by linarith [h.2.2.1.2],h.2.2.2.2.1⟩
      exact hp ⟨hpH,h.2.1⟩
    simp_rw [if_neg (hh _)]
    exact lintegral_zero
