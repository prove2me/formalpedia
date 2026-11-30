-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFinRow.rowToCol_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:41:09.916129+00:00
-- url     : https://prove2.me/submissions/dfe2e65f-aa4b-43db-bad3-ce99d862ec96

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_a5.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainIndependenceStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Theorems.hex_10.hex_29.Thm_GlobalTheory_CompanionTheory_TyFinRow_row_pat
import Theorems.hex_6a.hex_ec.Thm_GlobalTheory_CompanionTheory_TyFinRow_row_E
import Theorems.hex_ff.hex_7a.Thm_GlobalTheory_CompanionTheory_TyFinRow_j_pat
import Theorems.hex_fa.hex_cc.Thm_GlobalTheory_CompanionTheory_TyFinRow_j_E
import Theorems.hex_f5.hex_4c.Thm_GlobalTheory_CompanionTheory_TyFinRow_wh_eq_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinRow
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFinRow
theorem _root_.solution (hS : St.WhSym) (hC : St.ChainIndep) : St.RowToCol := by
  intro K _ _ _ N ψ₀ χ hψ hχ
  refine ⟨fun k a hak hkN => ?_, fun kk s hN => ?_⟩
  · have h : (N - (k - 1 - a)) + (k - 1 - a) = N := by omega
    have ho : a + 1 ≤ N - (k - 1 - a) := by omega
    have hk : k = a + 1 + (k - 1 - a) := by omega
    exact wh_eq_col K hS hC h ho (t := a) (by omega) ψ₀ hψ χ hχ (row_pat h ho hk) (row_E K h ho hk)
  · have h : (2 * s + 1) + kk = N := by omega
    have ho : s ≤ 2 * s + 1 := by omega
    exact wh_eq_col K hS hC h ho (t := s) (by omega) ψ₀ hψ χ hχ (j_pat h ho) (j_E K h ho)
end GlobalTheory.CompanionTheory.TyFinRow
