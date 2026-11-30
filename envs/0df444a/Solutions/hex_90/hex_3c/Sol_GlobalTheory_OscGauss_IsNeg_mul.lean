-- Prove2me | solution 1 for GlobalTheory.OscGauss.IsNeg.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:43.630634+00:00
-- url     : https://prove2.me/submissions/7b13a1a1-1c4e-43d1-bb79-f2c4376d0f8c

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Theorems.hex_fe.hex_bb.Thm_GlobalTheory_OscGauss_form_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss
variable {P Q : ℕ}
namespace GlobalTheory.OscGauss
namespace IsNeg
theorem _root_.solution {g : Mat P Q} (hg : gᴴ * Jm P Q * g = Jm P Q) {Y : Matrix (Ix P Q) (Fin Q) ℂ} (h : IsNeg Y) :
    IsNeg (g * Y) := by
  rwa [IsNeg, form_mul hg]
end IsNeg
end GlobalTheory.OscGauss
