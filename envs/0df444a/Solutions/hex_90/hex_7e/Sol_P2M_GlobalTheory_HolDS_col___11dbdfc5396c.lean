-- Prove2me | solution 1 for P2M_GlobalTheory_HolDS_col___11dbdfc5396c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:40:52.048237+00:00
-- url     : https://prove2.me/submissions/607e6812-e695-487c-9fb7-e6694dc8a0f1

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}
namespace GlobalTheory.HolDS
theorem _root_.solution (Z : Fin p × Fin q → ℂ) : (col Z).toBlocks₁₂ = Matrix.of fun i j => Z (i, j) := rfl
end GlobalTheory.HolDS
