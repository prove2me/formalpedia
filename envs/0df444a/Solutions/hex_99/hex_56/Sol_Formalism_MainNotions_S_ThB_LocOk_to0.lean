-- Prove2me | solution 1 for Formalism.MainNotions.S.ThB.LocOk.to0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:47.618433+00:00
-- url     : https://prove2.me/submissions/4b740d60-369e-47de-be12-76adcf5bc825

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.BasicNotions
namespace Formalism.MainNotions.S.ThB
namespace LocOk
theorem _root_.solution {D : D7} {Ch Cg : ℝ} {L : LocBessel D.R.k D.R.rS} {lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ}
    {ka b κ : ℝ} (h : LocOk D Ch Cg L lam0 ka b κ) : LocOk0 D Ch Cg L lam0 ka b κ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.to0, h.2.2.2.2.2.2⟩
end LocOk
end Formalism.MainNotions.S.ThB
