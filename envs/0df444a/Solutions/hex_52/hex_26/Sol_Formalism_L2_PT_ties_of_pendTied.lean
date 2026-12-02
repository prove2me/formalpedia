-- Prove2me | solution 1 for Formalism.L2.PT.ties_of_pendTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:35.234666+00:00
-- url     : https://prove2.me/submissions/e875c70a-ee1b-4264-a112-eb75eb567d32

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
import Theorems.hex_36.hex_23.Thm_Formalism_L2_PT_lzTied_of_pendTied
import Theorems.hex_8a.hex_bb.Thm_Formalism_L2_PT_ktyTie_of_pend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}
namespace Formalism.L2.PT
theorem _root_.solution (T : Formalism.L2.NormalizedTypesCompatibility D jE) (P : Pend D)
    (h : PendingDataCompatible T P) : LzCompatibility P ∧ KtyTie P :=
  ⟨lzTied_of_pendTied T P h, ktyTie_of_pend P⟩
end Formalism.L2.PT
