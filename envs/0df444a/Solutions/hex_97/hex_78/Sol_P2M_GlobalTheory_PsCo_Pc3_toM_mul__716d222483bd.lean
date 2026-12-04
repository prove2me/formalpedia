-- Prove2me | solution 1 for P2M_GlobalTheory_PsCo_Pc3_toM_mul__716d222483bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:18.063747+00:00
-- url     : https://prove2.me/submissions/5ab35a38-58a4-42b5-ad09-87f11e02e5fc

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Definitions.hex_48.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousExpGAndToMInv
import Definitions.hex_8b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRinvUJ
import Definitions.hex_f5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK expG inG)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
namespace GlobalTheory.PsCo.Pc3
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (a b : UJ ε) : toM (a * b) = toM a * toM b := rfl
end GlobalTheory.PsCo.Pc3
