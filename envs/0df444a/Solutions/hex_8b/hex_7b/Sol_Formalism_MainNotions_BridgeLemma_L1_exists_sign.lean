-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.exists_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:27.671933+00:00
-- url     : https://prove2.me/submissions/0fbb60e6-a0ff-4493-9431-e3cfcd793069

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_28.hex_42.Thm_Formalism_MainNotions_BridgeLemma_L1_card_SgIx_true
import Theorems.hex_78.hex_38.Thm_Formalism_MainNotions_BridgeLemma_L1_card_SgIx_false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open Formalism.MainNotions.BridgeLemma.L1
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma.L1
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) : ∃ s : Bool, Fintype.card (SgIx ε s) = min (pOf ε) (qOf ε) := by
  rcases le_total (pOf ε) (qOf ε) with h | h
  · exact ⟨true, by rw [card_SgIx_true, min_eq_left h]⟩
  · exact ⟨false, by rw [card_SgIx_false, min_eq_right h]⟩
end Formalism.MainNotions.BridgeLemma.L1
