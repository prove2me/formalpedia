-- Prove2me | solution 1 for GlobalTheory.HormanderLimit.enorm_sq_le_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:02.11789+00:00
-- url     : https://prove2.me/submissions/f9633f52-1829-434d-88d0-e4a54b096029

import Mathlib
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicDecreasingLimitExtension
import Theorems.hex_ac.hex_10.Thm_GlobalTheory_submean_sq_closedBall
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.L2DbarEstimates MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.HormanderLimit
namespace GlobalTheory.HormanderLimit
theorem _root_.solution {n : ℕ} {g : V n → ℂ} {c : V n} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) :
    ‖g c‖ₑ ^ 2 ≤ (volume (closedBall (0 : V n) r))⁻¹ * ∫⁻ z in closedBall c r, ‖g z‖ₑ ^ 2 := by
  have hd : DifferentiableOn ℂ (fun z => g (c + z)) (ball 0 r) :=
    hg.comp (by fun_prop) fun z hz => by simpa [mem_ball_iff_norm] using hz
  obtain ⟨-, h1, -⟩ := GlobalTheory.submean_sq_closedBall hr hd
  have h2 := (measurePreserving_add_left (volume : Measure (V n)) c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding (fun z => ‖g z‖ₑ ^ 2) (closedBall c r)
  have h3 : (fun z => c + z) ⁻¹' closedBall c r = closedBall 0 r := by
    ext z
    simp [mem_closedBall_iff_norm]
  rw [h3] at h2
  rw [← h2]
  simpa using h1
end GlobalTheory.HormanderLimit
