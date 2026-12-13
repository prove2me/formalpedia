-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianCharacteristicWitness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:27:33.291998+00:00
-- url     : https://prove2.me/submissions/846a4534-caf6-4939-822c-163bc8dcc8c4

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_db.hex_b9.Thm_RefractedLevy2010_Bridges_canonicalPathMarginals
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10.Exercise102Repair
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθp : 0 < X.ψ θ) (hσ : 0 < X.σ) :
    ∃ T : LevyKhintchineTriple, 0 < T.gaussianVariance ∧
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X.X t)) ξ =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
  obtain ⟨S,mS,Q,G,Y,hY,hLaw⟩ := RefractedLevy2010.Bridges.canonicalPathMarginals X
  letI : MeasurableSpace S := mS
  letI := Y.isProbability
  letI := X.isProbability
  have hn : ¬ ∀ᵐ w ∂Q, Antitone (fun t => Y.X t w) := by
    intro h
    have hb : ∀ᵐ w ∂Q, Real.exp (θ*Y.X 1 w) ≤ 1 := by
      filter_upwards [h] with w hw
      have hh : Y.X 1 w ≤ Y.X 0 w := hw (show (0 : ℝ≥0) ≤ 1 by positivity)
      rw [Y.X_zero w] at hh
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hh)
    have hp := integral_mono_ae (Y.laplace 1 θ hθ).1 (integrable_const _) hb
    rw [(Y.laplace 1 θ hθ).2] at hp
    have hp' : Real.exp (Y.ψ θ) ≤ 1 := by simpa [SpectrallyNegativeLevy.ψ] using hp
    rw [hY] at hp'
    exact hθp.not_ge (Real.exp_le_one_iff.mp hp')
  obtain ⟨D,hD,hψ⟩ := chapter_eight_source_model_of_avram Q G Y
    (avram_source_is_levy_process Q G Y)
    (rightContinuous_measurable_sections_joint_evaluation Y.X
      (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont)
    hn Y.ψ (fun _ _ => rfl)
  obtain ⟨G',A,_,_,hAσ,_,hAψ⟩ := source_filtered_avram_exact_triplet Q D Y.ψ hψ
  have hA := (Noba2018.Periodic.gaussianExponentAsymptotics A).1
  have hXQ := (Noba2018.Periodic.gaussianExponentAsymptotics X).1
  have hA' : Tendsto (fun s : ℝ => X.ψ s/s^2) atTop (𝓝 (A.σ^2/2)) :=
    hA.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => by rw [hAψ s hs,hY])
  have hσeq : A.σ^2/2 = X.σ^2/2 := tendsto_nhds_unique hA' hXQ
  have hv : 0 < D.triplet.gaussianVariance := by
    have hzero : (D.triplet.gaussianVariance : ℝ) = X.σ^2 := by
      rw [← D.gaussianVarianceMatch,← hAσ]
      linarith
    exact_mod_cast (by rw [hzero]; positivity : (0 : ℝ) < ↑D.triplet.gaussianVariance)
  refine ⟨D.triplet,hv,?_⟩
  intro t ξ
  rw [← hLaw t,← hD]
  exact D.characteristic t ξ
