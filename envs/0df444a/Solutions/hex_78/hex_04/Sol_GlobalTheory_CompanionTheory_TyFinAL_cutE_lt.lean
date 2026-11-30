-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFinAL.cutE_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:43:17.03941+00:00
-- url     : https://prove2.me/submissions/d3acdb6b-6035-4826-bc65-b5b78bb4a6a7

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_66.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Definitions.hex_c7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardJPat
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClauseAToL
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_CompanionTheory_TyFinAL_cutE_ne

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
    IsPatChar (fun i j : Fin N => i < j) (cutE K N k) := by
  refine ⟨fun i j h => ?_, fun i j l h h' => ?_⟩
  · have := (cutE_ne K h).1
    exact Fin.lt_def.2 (by omega)
  · by_contra hc
    have := (cutE_ne K hc).1
    have h1 := Fin.lt_def.1 h
    have h2 := Fin.lt_def.1 h'
    omega
end GlobalTheory.CompanionTheory.TyFinAL
