-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_proof_3ba4b9f3a36e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:41:42.587062+00:00
-- url     : https://prove2.me/submissions/fbb207ac-81b6-4217-86d9-f8bca3e139a8

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
import Theorems.hex_af.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_sndDeriv_I_I_2cad0751b348
import Theorems.hex_21.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_along_5097d6253b5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
theorem _root_.solution : LeviHolPerturb.Statement := by
  intro J _ ξ a φ z w hξ ha hφ hφ0 hdφ
  have haR : ContDiffAt ℝ 2 a z := ha.restrictScalars.contDiffAt
  have hφR : ContDiffAt ℝ 2 φ z := hφ.restrictScalars.contDiffAt
  have hu : ContDiffAt ℝ 2 (fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z :=
    hξ.mul (((haR.add hφR).norm_sq ℝ).sub (haR.norm_sq ℝ))
  have hw := along hξ ha hφ hφ0 hu w hdφ
  have hIw := along hξ ha hφ hφ0 hu (Complex.I • w) (by rw [map_smul, hdφ, smul_zero])
  refine ⟨hu, by simp [hφ0], hw.1, hIw.1, ?_⟩
  unfold leviForm
  rw [hw.2, hIw.2, sndDeriv_I_I hφ w, inner_neg_right]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
