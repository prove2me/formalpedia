-- Prove2me | solution 2 for GlobalTheory.T.lastMapHalf_recNums_of_log_levelPrime_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T23:25:09.968319+00:00
-- url     : https://prove2.me/submissions/4c4e32e7-9b42-41d4-af6f-c6cc6a6af820

import Mathlib
import Definitions.hex_80.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapHalfRecNumsOfLogLevelPrimeLe
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapHalfRecNumsOfLogLevelPrimeLeStatement
import Theorems.hex_6c.hex_7c.Thm_GlobalTheory_ColRows_LastSideProof_lastSide_of_logT_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (CY CT : ℝ) (N : NumDatum) (X : Fields) (Pr : Primes X) (W : Wts X Pr.Word N.R) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N) (J : Type) [Fintype J] (eJ : J ≃ Fin N.R.m) (R : RecNums J (RPl N.R)), WeightTie N W pl u δ → Sizes Pr W N.sc.a → GlobalTheory.Core.Ht2.SizeRowsS CY N δ → Real.log (Pr.T u : ℝ) ≤ CT * N.R.m * N.sc.L → 1 ≤ Pr.T u → Reads N eJ δ (Pr.T u) R → LastSide R CT (lastLog W u) := by
  first | exact @GlobalTheory.ColRows.LastSideProof.lastSide_of_logT_le | exact GlobalTheory.ColRows.LastSideProof.lastSide_of_logT_le | (intros; apply GlobalTheory.ColRows.LastSideProof.lastSide_of_logT_le <;> assumption)
end _root_.GlobalTheory.T
