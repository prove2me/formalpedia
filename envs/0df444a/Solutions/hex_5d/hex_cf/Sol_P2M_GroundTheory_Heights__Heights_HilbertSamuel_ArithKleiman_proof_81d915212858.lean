-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithKleiman_proof_81d915212858
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:54.21838+00:00
-- url     : https://prove2.me/submissions/fdfa44bb-9bde-4bb7-b146-23a0d4aa5b9e

import Mathlib
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_da.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleiman
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_ea.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PArithKleiman
import Theorems.hex_75.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithKleiman_trivial_hyps_b6591552c210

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ArithKleiman
theorem _root_.solution (hMix : MixedKleiman.Statement) : ArithKleiman.Statement := by
  intro K _ ι _ P P0 D A II hII hP hP0 hsemi hnef hconj hW
  obtain ⟨ha, hs, hm, hc⟩ := ArithKleiman.trivial_hyps (ι := ι) P P0
  have h := hMix K ι P P0 (D + 1) A (constLine 0) 0 II hII (Nat.succ_pos D) hP hP0 hsemi hnef hconj hW ha hs hm hc
    (D + 1) le_rfl
  have hl : (fun i : Fin (D + 1) => if (i : ℕ) < D + 1 then A else constLine 0) = fun _ => A :=
    funext fun i => if_pos i.isLt
  rwa [hl] at h
end ArithKleiman
end GroundTheory.Heights₂.Heights.HilbertSamuel
