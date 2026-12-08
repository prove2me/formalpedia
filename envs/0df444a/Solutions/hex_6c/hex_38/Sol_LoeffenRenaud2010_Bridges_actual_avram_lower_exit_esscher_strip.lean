-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_lower_exit_esscher_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:24:05.863935+00:00
-- url     : https://prove2.me/submissions/399436a8-c2c2-4c3a-b771-a94b1c9fd4ab

import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_da.hex_5f.Thm_LoeffenRenaud2010_Bridges_avram_scale_as_chapter_eight
import Theorems.hex_42.hex_9c.Thm_LoeffenRenaud2010_Bridges_lower_exit_esscher_payoff_measurable
import Theorems.hex_b9.hex_c6.Thm_LoeffenRenaud2010_Bridges_lower_exit_payoff_path_transport_small_chart
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_8f.hex_bf.Thm_Kyprianou_Ch08_StageB_source_positive_esscher_strip
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x θ : ℝ) (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hθφ : θ < φ) :
    (∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X.X q θ x w ∂P) =
      Real.exp (θ*x) * (1 + (q-X.ψ θ) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) -
      (q-X.ψ θ)/(φ-θ)*W x := by
  classical
  obtain ⟨Z,mZ,κ,hκ,G,Y,hpath,hc,hσ,hν⟩ :=
    LoeffenRenaud2010.Bridges.canonical_real_path_law X
  letI : MeasurableSpace Z := mZ
  let Q : Measure Z := P.map κ
  letI : IsProbabilityMeasure Q := Y.isProbability
  have hψ (r : ℝ) : X.ψ r = Y.ψ r := by
    unfold SpectrallyNegativeLevy.ψ
    rw [hc,hσ,hν]
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone Y φ hφ.le
    (by rw [← hψ,hr.1.2]; exact hq)
  have hYm (t : ℝ≥0) : Measurable (Y.X t) := (Y.adapted t).mono (G.le t) le_rfl
  have hJ : Measurable (fun z : ℝ≥0 × Z => Y.X z.1 z.2) := by
    exact AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y.X
      hYm (fun w t => Y.rightCont w t)
  have hL := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q G Y
  obtain ⟨D,hDY,hD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
      Q G Y hL hJ hNA X.ψ (fun r _ => hψ r)
  obtain ⟨S,hS,_⟩ := Kyprianou.Ch08.StageB.source_result81_scale_exists_positive Z Q D X.ψ hD
  obtain ⟨hW',hPhi⟩ := LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight X q φ hq hφ hr hconv hψ0 W hW
  let F (d : ℝ) := if d = q then W else S d
  have hF : Kyprianou.Ch08.StageB.HasSourceScaleFamily X.ψ F := by
    intro d hd
    by_cases h : d = q
    · simpa [F,h] using hW'
    · simpa [F,h] using hS d hd
  have hForm := Kyprianou.Ch08.StageB.source_positive_esscher_strip Z Q D X.ψ hD F hF x θ q hx hθ hq
    (by simpa only [hPhi] using hθφ)
  rw [hDY,hPhi] at hForm
  have hClock := (Kyprianou.Ch08.StageB.strict_passage_extended_clocks_measurable
    Y.X (-x) hYm (fun w t => Y.rightCont w t)).2
  have hPay := LoeffenRenaud2010.Bridges.lower_exit_esscher_payoff_measurable Y.X q θ x hJ hClock
  rw [LoeffenRenaud2010.Bridges.lower_exit_payoff_path_transport_small_chart P κ hκ X.X Y.X hpath q θ x hPay] at hForm
  simpa [F] using hForm
