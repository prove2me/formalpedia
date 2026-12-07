-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.TyFin.glReindex_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:28:03.901034+00:00
-- url     : https://prove2.me/submissions/c62a63b4-dfde-40ee-bb2d-44362b2a23ab

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsomorphismProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
omit [Fintype K] [DecidableEq K]
theorem solution (g : GL α K) : glReindex K (Equiv.refl α) g = g := by 
  first | rfl | exact le_rfl | simp
