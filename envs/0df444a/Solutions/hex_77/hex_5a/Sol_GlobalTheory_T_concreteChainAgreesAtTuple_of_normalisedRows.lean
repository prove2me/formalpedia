-- Prove2me | solution 1 for GlobalTheory.T.concreteChainAgreesAtTuple_of_normalisedRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:39:40.581596+00:00
-- url     : https://prove2.me/submissions/f095a8e6-9e66-4051-aa86-e3c06e0220e9

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConcreteChainAgreesAtTupleOfNormalisedRows
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_de.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConcreteChainAgreesAtTupleOfNormalisedRowsStatement
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_e0.hex_4e.Thm_GlobalTheory_Svd_tiesAt_of_rowPin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Ctx) (β : BPt K), β.Is (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) → ∀ μ, GlobalTheory.AtG.TiesAt β.D β.O.ex.errX β.O.X μ := by
  first | exact @GlobalTheory.Svd.tiesAt_of_rowPin | exact GlobalTheory.Svd.tiesAt_of_rowPin | (intros; apply GlobalTheory.Svd.tiesAt_of_rowPin <;> assumption)
end _root_.GlobalTheory.T
