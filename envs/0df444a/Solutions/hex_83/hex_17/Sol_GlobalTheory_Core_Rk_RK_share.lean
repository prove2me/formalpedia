-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RK.share
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:12.843794+00:00
-- url     : https://prove2.me/submissions/917fafc0-cbf5-4105-bc24-b21abd99ab16

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
namespace RK
theorem _root_.solution {D : D7} {u : D.what₂.Word} (h : RK D u) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) : RKShare ρ D u := by
  have h1 : dU D u < 2 * rkC (D.mem u).C (D.mem u).A (D.mem u).P := h
  refine ⟨by omega, ?_⟩
  have h2 : (dU D u : ℝ) < 2 * (rkC (D.mem u).C (D.mem u).A (D.mem u).P : ℝ) := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ (dU D u : ℝ) := by positivity
  nlinarith
end RK
end GlobalTheory.Core.Rk
