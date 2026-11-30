-- Prove2me | solution 1 for Formalism.MainNotions.S.GramWordSpace.IsInvC.isInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:25.500137+00:00
-- url     : https://prove2.me/submissions/664fd6e9-70dd-4a41-bfd3-247c8b1e69a3

import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Theorems.hex_6b.hex_f5.Thm_Formalism_MainNotions_S_GramWordSpace_CkAt_of_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology NumberField
open scoped ContDiff ComplexOrder nonZeroDivisors
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.GramWordSpace
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.S.GramWordSpace
namespace IsInvC
theorem _root_.solution {Lt : Lev} {o : ℕ} {Θ : Lt.GF → Lt.GF} (h : IsInvC Lt o Θ) : Lt.IsInv Θ := by
  intro h₀ hh₀ n hn h' hh' n' hn' F hF g hg
  exact h h₀ hh₀ n hn h' hh' n' hn' F (fun g' hg' => CkAt.of_smooth hF o hg') g hg
end IsInvC
end Formalism.MainNotions.S.GramWordSpace
