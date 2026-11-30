-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RKL.phi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:32:54.265613+00:00
-- url     : https://prove2.me/submissions/3f1dcc8b-b1c6-42b0-b8e8-0804046f4d26

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram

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
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace RKL
theorem _root_.solution (h : RKL D Am u) : Phi D Am u ≠ 0 := by
  intro h0
  have h1 := h.2
  unfold rkL at h1
  rw [h0, LinearMap.range_zero, finrank_bot] at h1
  omega
end RKL
end GlobalTheory.Core.Rk
