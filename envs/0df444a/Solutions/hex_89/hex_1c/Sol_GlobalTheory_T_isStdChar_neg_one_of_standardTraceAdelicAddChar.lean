-- Prove2me | solution 1 for GlobalTheory.T.isStdChar_neg_one_of_standardTraceAdelicAddChar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:02.123998+00:00
-- url     : https://prove2.me/submissions/bd04d980-2aa9-47f0-b236-f4147db0a3d5

import Mathlib
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_5b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddCharStatement
import Theorems.hex_7e.hex_7f.Thm_GlobalTheory_StdCharFromIsStd_isStdChar_of_isStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ → IsStdChar D ψ (-1) := by
  first | exact @GlobalTheory.StdCharFromIsStd.isStdChar_of_isStd | exact GlobalTheory.StdCharFromIsStd.isStdChar_of_isStd | (intros; apply GlobalTheory.StdCharFromIsStd.isStdChar_of_isStd <;> assumption)
