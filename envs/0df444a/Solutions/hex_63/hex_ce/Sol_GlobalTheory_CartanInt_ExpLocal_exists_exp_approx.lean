-- Prove2me | solution 1 for GlobalTheory.CartanInt.ExpLocal.exists_exp_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:48.33361+00:00
-- url     : https://prove2.me/submissions/8612b53d-0deb-4a54-b41a-7ffccccada22

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_ac.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_CompactDualExists_exp_strict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open Filter Topology
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.ExpLocal
attribute [local instance] GlobalTheory.CompactDualExists.sumNormedAddCommGroup
  GlobalTheory.CompactDualExists.sumNormedSpace
namespace GlobalTheory.CartanInt.ExpLocal
theorem _root_.solution (n : Type) [Fintype n] [DecidableEq n] :
    ∃ r : ℝ, 0 < r ∧ ∀ Y : Matrix n n ℂ, ‖Y‖ < r →
      ‖NormedSpace.exp Y - 1 - Y‖ ≤ 1 / 21 * ‖Y‖ := by
  have h := (GlobalTheory.CompactDualExists.exp_strict (n := n)).hasFDerivAt
  have h2 := h.isLittleO.def (c := 1 / 21) (by norm_num)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨r, hr, fun Y hY => ?_⟩
  have h3 := H Y (mem_ball_zero_iff.2 hY)
  rw [NormedSpace.exp_zero, sub_zero] at h3
  exact h3
end GlobalTheory.CartanInt.ExpLocal
