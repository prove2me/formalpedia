-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.interlace_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:49:12.190263+00:00
-- url     : https://prove2.me/submissions/fef77070-95b7-4296-8d89-eb003636c198

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_5f.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lamZ_lamNat
import Theorems.hex_d8.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_cast
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) : Formalism.BranchingDeterminantCap.Interlace (Formalism.BranchingDeterminantCap.lamZ (lamNat lt)) (fun i => (sgNat sg i : ℤ)) := by
  rw [lamZ_lamNat lt h0, sgNat_cast lt sg h0 hI]
  exact fun i => ⟨(hI i).2, (hI i).1⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
