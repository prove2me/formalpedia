-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.shiftedDoubleScaleGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:58:49.457485+00:00
-- url     : https://prove2.me/submissions/e1ad7b53-894f-49b7-acf1-a819759abed1

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7b.hex_ef.Thm_Noba2018_Periodic_Bridges_shiftedCausalGenerator
import Theorems.hex_28.hex_38.Thm_Noba2018_Periodic_Bridges_scaleDoubleZeroJets
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_31.hex_50.Thm_Noba2018_Periodic_Bridges_secondScalePrimitiveNoStanding
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : RiskModel L) (d : ℝ) (hd : 0 < d) (V : ℝ → ℝ)
    (hV : IsScaleFunction L d V) (b x : ℝ) :
    let D (z : ℝ) := Wdouble V (z-b)
    L.GeneratorIntegrable D x ∧ discountedGenerator L d D x = (if x ≤ b then 0 else x-b) ∧
    Differentiable ℝ D ∧ (0 < L.σ → Differentiable ℝ (deriv D)) := by
  obtain ⟨hZ,hD0,hD2⟩ := Noba2018.Periodic.Bridges.scaleDoubleZeroJets V
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  obtain ⟨hBC,hBD,hD⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hB1 : ContDiffOn ℝ 1 (Wbar V) (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun t ht => (hBD t (show 0 < t from ht).ne').differentiableAt.differentiableWithinAt
    · exact (contDiffOn_zero.2 (hV.2.2.1.mono Ioi_subset_Ici_self)).congr
        (fun t ht => (hBD t (show 0 < t from ht).ne').deriv)
  have hU2 : ContDiffOn ℝ 2 (Wdouble V) (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    · exact hB1.congr (fun t _ => (hD t).deriv)
  have hU : Continuous (Wdouble V) := continuous_iff_continuousAt.2 (fun t => (hD t).continuousAt)
  have hInt := Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness L (Wdouble V)
    (fun t ht => hZ t ht.le) hU.continuousOn ⟨fun _ => hU2.of_le (by norm_num),fun _ => hU2⟩
  have hG := Noba2018.Periodic.Bridges.secondScalePrimitiveNoStanding L hL d hd V hV
  have hJet : L.σ = 0 ∨ iteratedDeriv 2 (Wdouble V) 0 = 0 := by
    by_cases h : L.σ = 0
    · exact Or.inl h
    · exact Or.inr (hD2 (scaleFunction_zero_origin_gaussian_without_standing L d hd V hV
        (lt_of_le_of_ne L.σ_nonneg (Ne.symm h))))
  obtain ⟨hi,hg⟩ := Noba2018.Periodic.Bridges.shiftedCausalGenerator L d b (Wdouble V) id
    hZ hD0 hJet (fun t ht => ⟨hInt t ht,hG t ht⟩) x
  have hdAll : Differentiable ℝ (Wdouble V) := fun t => (hD t).differentiableAt
  refine ⟨hi,hg,hdAll.comp (differentiable_id.sub_const b),?_⟩
  intro hσ
  have hv0 := scaleFunction_zero_origin_gaussian_without_standing L d hd V hV hσ
  have hL0 : ContinuousWithinAt V (Iic 0) 0 := by
    apply (continuousWithinAt_congr (f := fun _ : ℝ => (0 : ℝ)) (g := V) ?_ hv0).2
      continuousWithinAt_const
    intro z hz
    rcases lt_or_eq_of_le (show z ≤ 0 from hz) with h | h
    · exact hV.1 z h
    · rw [h,hv0]
  have hV0c : ContinuousAt V 0 := by
    simpa only [Iic_union_Ici,continuousWithinAt_univ] using
      hL0.union (hV.2.2.1 0 (mem_Ici.mpr le_rfl))
  obtain ⟨hVm,_,_,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal V hV.1 hV.2.1 hV.2.2.2.1
  have hBD0 : HasDerivAt (Wbar V) (V 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hVm.intervalIntegrable (a := 0) (b := 0))
      hVm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hV0c
  have hbD : Differentiable ℝ (Wbar V) := by
    intro t
    by_cases ht : t = 0
    · subst t
      exact hBD0.differentiableAt
    · exact (hBD t ht).differentiableAt
  have he : deriv (fun z => Wdouble V (z-b)) = fun z => Wbar V (z-b) := by
    funext z
    rw [deriv_comp_sub_const,(hD (z-b)).deriv]
  rw [he]
  exact hbD.comp (differentiable_id.sub_const b)
