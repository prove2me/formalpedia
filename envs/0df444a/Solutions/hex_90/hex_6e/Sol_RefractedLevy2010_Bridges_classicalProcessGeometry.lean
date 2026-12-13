-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalProcessGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:55:10.817837+00:00
-- url     : https://prove2.me/submissions/3b711016-ebd9-47e0-ada7-9a3bfa4a7915

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_72.hex_54.Thm_RefractedLevy2010_Bridges_predictablePrestate
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) :
    let U := baseProcess X x
    Adapted 𝓕 U ∧ Regular U ∧ (∀ ω, U 0 ω = x) ∧
      Measurable (fun p : ℝ≥0 × Ω => leftValue U p.1 p.2) ∧
      (∀ ω, Measurable fun t : ℝ≥0 => X.X t ω-Function.leftLim (fun s => X.X s ω) t) ∧
      (∀ ω t, 0 < t → U t ω-leftValue U t ω =
        X.X t ω-Function.leftLim (fun s => X.X s ω) t) := by
  let U := baseProcess X x
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hA : Adapted 𝓕 U := fun t => measurable_const.add (X.adapted t)
  have hReg : Regular U := by
    refine ⟨measurable_const.add hX,fun ω t => continuousWithinAt_const.add (X.rightCont ω t),?_⟩
    intro ω t ht
    obtain ⟨l,hl⟩ := X.leftLim ω t ht
    exact ⟨x+l,hl.const_add x⟩
  have h0 (ω : Ω) : U 0 ω = x := by simp [U,baseProcess,X.X_zero]
  let mStd := @Prod.instMeasurableSpace ℝ≥0 Ω inferInstance mΩ
  have hLe : 𝓕.predictable ≤ mStd := by
    apply MeasurableSpace.generateFrom_le
    rintro E (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod (𝓕.le 0 A hA)
    · exact (measurableSet_Ioi (a := t)).prod (𝓕.le t A hA)
  have hPre : Measurable[mStd] (fun p : ℝ≥0 × Ω => leftValue U p.1 p.2) :=
    (RefractedLevy2010.Bridges.predictablePrestate 𝓕 U hA hReg).mono hLe le_rfl
  have he (ω : Ω) (t : ℝ≥0) : leftValue U t ω = x+Function.leftLim (fun s => X.X s ω) t := by
    by_cases ht : t = 0
    · subst t
      rw [leftValue,if_pos rfl,leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le),
        X.X_zero,add_zero,h0]
    · have htp := pos_iff_ne_zero.mpr ht
      haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,htp⟩
      obtain ⟨l,hl⟩ := X.leftLim ω t htp
      rw [leftValue,if_neg ht]
      change liminf (fun s => x+X.X s ω) (𝓝[<] t) = _
      rw [(hl.const_add x).liminf_eq,leftLim_eq_of_tendsto hl]
  refine ⟨hA,hReg,h0,hPre,?_,?_⟩
  · intro ω
    have hXt : Measurable (fun t => X.X t ω) := hX.comp (measurable_id.prodMk measurable_const)
    have hPre' : Measurable (fun t => leftValue U t ω) :=
      hPre.comp (measurable_id.prodMk measurable_const)
    have hL : (fun t => Function.leftLim (fun s => X.X s ω) t) =
        (fun t => leftValue U t ω-x) := by funext t; rw [he]; ring
    have hLf : Measurable (fun t => Function.leftLim (fun s => X.X s ω) t) := by
      rw [hL]
      exact hPre'.sub_const x
    exact hXt.sub hLf
  · intro ω t ht
    rw [he]
    change x+X.X t ω-(x+Function.leftLim (fun s => X.X s ω) t) = _
    ring
