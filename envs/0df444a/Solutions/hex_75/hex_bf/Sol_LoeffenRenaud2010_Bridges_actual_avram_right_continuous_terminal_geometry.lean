-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:49:09.465158+00:00
-- url     : https://prove2.me/submissions/ec24d78b-6fbc-448d-beba-a2a371941e55

import Theorems.hex_65.hex_d0.Thm_LoeffenRenaud2010_Bridges_lower_exit_terminal_nonpositive
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissible X x D)
    (hR : ∀ w t, ContinuousWithinAt (fun s => D s w) (Ici t) t) :
    LoeffenRenaud2010.admissible X x D ∧
    Measurable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) ∧
    (∀ w, ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0) ∧
    (∀ w, ruinTime X x D w = 0 → LoeffenRenaud2010.terminalSurplus X x D w = 0) := by
  let T (w : Ω) : ℝ≥0∞ := ruinTime X x D w
  have hmT : Measurable T := AvramDividend.Classical.ruinTime_measurable X x D hD.1
  have hL (w : Ω) (t : ℝ≥0) : rightLimit D t w = D t w :=
    AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous D w t (hD.1.2.1 w) (hR w t)
  have he (w : Ω) : LoeffenRenaud2010.terminalSurplus X x D w =
      riskProcess X x D (T w).toNNReal w := by simp [LoeffenRenaud2010.terminalSurplus,hL,T,riskProcess]
  have hr (w : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => riskProcess X x D s w) (Ici t) t :=
    (continuousWithinAt_const.add (X.rightCont w t)).sub (hR w t)
  have hr0 (w : Ω) : riskProcess X x D 0 w = x := by simp [riskProcess,hD.1.1,X.X_zero]
  have hClock (w : Ω) : T w = sInf {r : ℝ≥0∞ | ∃ u : ℝ≥0,
      0 < u ∧ (u : ℝ≥0∞) = r ∧ riskProcess X x D u w < 0} := by
    unfold T ruinTime
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨u,_,rfl,hu⟩
      exact (iInf_le _ u).trans (iInf_le _ hu)
    · apply le_iInf
      intro u
      apply le_iInf
      intro hu
      have hp : 0 < u := by
        by_contra! h
        have h0 : u = 0 := le_antisymm h zero_le
        rw [h0,hr0] at hu
        exact (not_lt_of_ge hx) hu
      exact sInf_le ⟨u,hp,rfl,hu⟩
  have hn (w : Ω) (ht : T w ≠ ⊤) : LoeffenRenaud2010.terminalSurplus X x D w ≤ 0 := by
    rw [he]
    exact LoeffenRenaud2010.Bridges.lower_exit_terminal_nonpositive
      (fun t => riskProcess X x D t w) (T w).toNNReal (hr w _) ((ENNReal.coe_toNNReal ht).trans (hClock w))
  refine ⟨⟨hD,fun w t _ _ => hL w t⟩,?_,hn,?_⟩
  · have hm (t : ℝ≥0) : Measurable (riskProcess X x D t) :=
      (measurable_const.add ((X.adapted t).mono (𝓕.le t) le_rfl)).sub
        ((hD.1.2.2.2 t).mono (𝓕.le t) le_rfl)
    have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
      (riskProcess X x D) hm hr
    change Measurable (fun w => if T w = ⊤ then 0 else
        Real.exp (-q*(T w).toReal) * (0 + 1 * LoeffenRenaud2010.terminalSurplus X x D w))
    simp_rw [he,one_mul,zero_add]
    exact Measurable.ite (hmT (measurableSet_singleton _)) measurable_const
      ((Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hmT).const_mul (-q))).mul
        (hJ.comp ((ENNReal.measurable_toNNReal.comp hmT).prodMk measurable_id)))
  · intro w ht
    have H := hn w (by simp [show T w = 0 from ht])
    have HH : LoeffenRenaud2010.terminalSurplus X x D w = x := by
      simpa only [show T w = 0 from ht, ENNReal.toNNReal_zero, hr0] using he w
    linarith
