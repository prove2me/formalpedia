-- Prove2me | solution 1 for GlobalTheory.ColumnNormCompare.SizeRows.eTau_tauPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:38:44.266215+00:00
-- url     : https://prove2.me/submissions/fdee3c4c-153e-42a2-8d9a-8e79c10ad7db

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLeLOfLeCond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnNormCompare GlobalTheory.ColumnNormCompare.SizeRows
variable {D : D7} {large₂ : SizeData₂ D}
namespace GlobalTheory.ColumnNormCompare.SizeRows
theorem _root_.solution (z : RPl D.R) : (D.eTau (tauPl D z) : D.R.GG) = G.plGG D z := by
  unfold tauPl
  rw [Equiv.apply_symm_apply]
end GlobalTheory.ColumnNormCompare.SizeRows
