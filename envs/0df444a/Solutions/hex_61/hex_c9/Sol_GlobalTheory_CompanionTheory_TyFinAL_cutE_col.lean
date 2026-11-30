-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFinAL.cutE_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:04:09.368367+00:00
-- url     : https://prove2.me/submissions/d2473c49-4f90-47c7-8f8c-37d398c04b6b

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_66.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Definitions.hex_c7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardJPat
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClauseAToL
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_CompanionTheory_TyFinAL_cutE_ne
import Theorems.hex_78.hex_04.Thm_GlobalTheory_CompanionTheory_TyFinAL_cutE_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinAL
open ReciprocityTheory.Ty.Fin.Lq
namespace GlobalTheory.CompanionTheory.TyFinAL
theorem _root_.solution (K : Type) [Field K] [Fintype K] [DecidableEq K] (N k : ℕ) :
    IsPatChar (colPat N k) (cutE K N k) := by
  refine ⟨fun i j h => ?_, fun i j l h h' => (cutE_lt K N k).2 i j l h.1 h'.1⟩
  exact ⟨(cutE_lt K N k).1 i j h, (cutE_ne K h).2⟩
end GlobalTheory.CompanionTheory.TyFinAL
