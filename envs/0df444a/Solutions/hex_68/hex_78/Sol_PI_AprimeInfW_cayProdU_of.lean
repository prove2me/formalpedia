-- Prove2me | solution 1 for PI.AprimeInfW.cayProdU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:57.56035+00:00
-- url     : https://prove2.me/submissions/8f408ed8-cc75-490e-bf6d-a36ea29a7cf3

import Mathlib
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace PI.AprimeInfW
theorem _root_.solution (hC : CayDensG) (hP : SumLPres) : CayProdU := by
  intro n ε m h hmh horth ι η _ _ L₀ L₁ hG
  obtain ⟨r₀, hr₀, f₀, hm, hc, h0, hS⟩ := hC n ε hG
  obtain ⟨_, hPS⟩ := hP n ε m h hmh horth ι η L₀ L₁
  set F := sumL ε m h hmh L₀ L₁ with hF
  have hFc : Continuous F := LinearMap.continuous_of_finiteDimensional F
  refine ⟨r₀ / 2, by positivity, fun p => f₀ (F p), hc.comp_of_eq hFc.continuousAt (map_zero F), ?_,
    hm.comp hFc.measurable, ?_⟩
  · show f₀ (F 0) = gaugeU ε
    rw [map_zero]
    exact h0
  · intro S hSb hSm
    obtain ⟨hFSm, hint⟩ := hPS S hSm
    have hsub : F '' S ⊆ ball (0 : gLie ε) r₀ := by
      rintro _ ⟨p, hp, rfl⟩
      have hp' := hSb hp
      rw [mem_ball_zero_iff] at hp' ⊢
      have h1 : ‖p.1‖ < r₀ / 2 := lt_of_le_of_lt (norm_fst_le p) hp'
      have h2 : ‖p.2‖ < r₀ / 2 := lt_of_le_of_lt (norm_snd_le p) hp'
      have e : ‖F p‖ = ‖(L₀ p.1 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) +
          (L₁ p.2 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ := rfl
      rw [e]
      calc _ ≤ ‖(L₀ p.1 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ +
            ‖(L₁ p.2 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ := norm_add_le _ _
        _ = ‖p.1‖ + ‖p.2‖ := by
          rw [show ‖(L₀ p.1 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ = ‖p.1‖ from L₀.norm_map p.1,
            show ‖(L₁ p.2 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ = ‖p.2‖ from L₁.norm_map p.2]
        _ < r₀ := by linarith
    have himg : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ η =>
        cayR ε ((L₀ p.1 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) +
          (L₁ p.2 : EuclideanSpace ℝ (Fin n × Fin n × Bool)))) '' S =
        (fun x : gLie ε => cayR ε (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) '' (F '' S) :=
      (Set.image_image (fun x : gLie ε => cayR ε (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) F S).symm
    rw [himg, hS _ hsub hFSm,
      hint (fun x => ENNReal.ofReal (f₀ x)) (ENNReal.measurable_ofReal.comp hm)]
end PI.AprimeInfW
