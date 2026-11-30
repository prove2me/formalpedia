-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GMon.divide
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:36:43.594898+00:00
-- url     : https://prove2.me/submissions/e5b0827d-4f07-4f7f-8939-fe1c964742b5

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Theorems.hex_99.hex_24.Thm_PositivityTheory_UnitarySelfGeneration_GMon_isBigO_coord
import Theorems.hex_77.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RiemannExtensionAnalytic_analyticOnNhd_of_differentiableOn_c966cce3f6fd
import Theorems.hex_94.hex_29.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RiemannExtensionAnalytic_proof_9f4f3171a0d7
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}
namespace PositivityTheory.UnitarySelfGeneration.GMon
theorem _root_.solution {G : (Fin e → ℂ) → ℂ} {r : ℝ} (i : Fin e) (hG : AnalyticOnNhd ℂ G (ball 0 r))
    (h0 : ∀ z ∈ ball (0 : Fin e → ℂ) r, z i = 0 → G z = 0) :
    ∃ G' : (Fin e → ℂ) → ℂ, AnalyticOnNhd ℂ G' (ball 0 r) ∧ ∀ z ∈ ball (0 : Fin e → ℂ) r, G z = z i * G' z := by
  have hi : Differentiable ℂ (fun z : Fin e → ℂ => z i) := by fun_prop
  obtain ⟨F, hF, hE⟩ := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.RiemannExtensionAnalytic.proof e (ball 0 r)
    (fun z => z i) (fun z => G z / z i) isOpen_ball hi.differentiableOn
    (by
      rintro V hV - ⟨z, hz⟩
      have hd : Dense ((fun z : Fin e → ℂ => z i) ⁻¹' ({0}ᶜ)) :=
        (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval i)
      obtain ⟨w, hw1, hw2⟩ := hd.inter_open_nonempty V hV ⟨z, hz⟩
      exact ⟨w, hw1, hw2⟩)
    (fun z hz => ((hG z hz.1).div ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => ℂ) i).analyticAt z)
      hz.2).differentiableAt.differentiableWithinAt)
    (by
      intro τ hτ
      by_cases hτi : τ i = 0
      · obtain ⟨C, hC⟩ := isBigO_coord i (hG τ hτ) hτi
          (by filter_upwards [isOpen_ball.mem_nhds hτ] with z hz using h0 z hz)
        refine ⟨_, hC, (isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset ?_⟩
        rintro _ ⟨z, ⟨⟨h1, -⟩, h2⟩, rfl⟩
        have h3 : 0 < ‖z i‖ := norm_pos_iff.mpr h2
        simp only [mem_closedBall, dist_zero_right, norm_div]
        rw [div_le_iff₀ h3]
        exact h1
      · have hc : ContinuousAt (fun z => G z / z i) τ :=
          (hG τ hτ).continuousAt.div hi.continuous.continuousAt hτi
        refine ⟨_, hc (ball_mem_nhds _ one_pos), (isBounded_ball (x := G τ / τ i) (r := 1)).subset ?_⟩
        rintro _ ⟨z, ⟨⟨h1, -⟩, -⟩, rfl⟩
        exact h1)
  refine ⟨F, GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.RiemannExtensionAnalytic.analyticOnNhd_of_differentiableOn
    isOpen_ball hF, fun z hz => ?_⟩
  by_cases hzi : z i = 0
  · rw [h0 z hz hzi, hzi, zero_mul]
  · rw [hE ⟨hz, hzi⟩]
    field_simp
end PositivityTheory.UnitarySelfGeneration.GMon
