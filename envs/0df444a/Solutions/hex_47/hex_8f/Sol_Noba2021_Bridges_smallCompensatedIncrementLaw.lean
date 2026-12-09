-- Prove2me | solution 1 for Noba2021.Bridges.smallCompensatedIncrementLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:52:05.585194+00:00
-- url     : https://prove2.me/submissions/45b8baca-c9fd-4739-b224-80018f6a1f21

import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hS : ν (Ioo (-1:ℝ) 1)ᶜ=0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      ∃ (P : Measure Ω) (pP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := pP
        ∃ X : ℝ≥0 → Ω → ℝ, IsLevyProcess X P ∧
          (∀ t, Measurable (X t) ∧ Integrable (X t) P ∧
            Integrable (fun ω => (X t ω)^2) P ∧ (∫ ω, X t ω ∂P)=0) ∧
          ∀ t ξ, charFun (P.map (X t)) ξ =
            Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, levyCompensatedIntegrand ξ z ∂ν)) := by
  obtain ⟨hSigma,Ω,mΩ,P,pP,B,N,G,L,X,F,_,_,_,_,hX,_,hM,h2,_,hExp,_,_,_⟩ :=
    Kyprianou.levyItoDecompositionCorrected 0 0 ν hν
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := pP
  refine ⟨Ω,mΩ,P,pP,X,hX,?_,?_⟩
  · intro t
    have H := hM.setIntegral_eq (show (0:ℝ≥0)≤t from zero_le)
      (s := univ) MeasurableSet.univ
    simp only [Measure.restrict_univ,hX.start_zero] at H
    exact ⟨(hM.stronglyMeasurable t).measurable.mono (F.le t) le_rfl,hM.integrable t,
      (h2 t).integrable_sq,by simpa only [integral_zero] using H.symm⟩
  · intro t ξ
    have he : ν.restrict (Ioo (-1:ℝ) 1)=ν :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS)
    have H := hExp t ξ
    rw [he] at H
    exact H
