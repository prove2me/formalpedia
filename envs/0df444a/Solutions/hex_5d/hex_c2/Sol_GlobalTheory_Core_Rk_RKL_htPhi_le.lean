-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RKL.htPhi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:45.902808+00:00
-- url     : https://prove2.me/submissions/fab4af39-c524-4ef1-8926-2da793795ffa

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_Core_Rk_RKL_phi_ne_zero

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
theorem _root_.solution (h : RKL D Am u) {t : ℝ} (ht : HtPhiLe D Am u t) : htPhi D Am u ≤ t :=
  ht.2 (RKL.phi_ne_zero D Am u h)
end RKL
end GlobalTheory.Core.Rk
