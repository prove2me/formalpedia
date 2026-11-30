-- Prove2me | solution 1 for GlobalTheory.UnivAction.tauU_symPart_of_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:38:05.656064+00:00
-- url     : https://prove2.me/submissions/dd36ac65-ff04-4734-b54e-34d570ce2ef0

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackFormStatement
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalyticStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UnivAction
namespace GlobalTheory.UnivAction
theorem _root_.solution {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (h : A.IsSymm) :
    tauU (symPart A) = A := by
  ext i j
  simp only [tauU, symPart, Matrix.of_apply]
  rw [h.apply i j]
  ring
end GlobalTheory.UnivAction
