-- Prove2me | solution 1 for GlobalTheory.T.root_substitution_lambda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:50:21.186+00:00
-- url     : https://prove2.me/submissions/451bfdf5-2122-4c0f-9f40-1181d04ce5c4

import Mathlib
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionLambda
import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_6f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionLambdaStatement
import Theorems.hex_7d.hex_dc.Thm_GlobalTheory_RelabDR_aeval_rootSub_lamA
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D), aeval (GlobalTheory.RelabDR.rootSub O) (lamA D.what₂.Tau O.N O.j) = -∑ z, X z := by
  first | exact @GlobalTheory.RelabDR.aeval_rootSub_lamA | exact GlobalTheory.RelabDR.aeval_rootSub_lamA | (intros; apply GlobalTheory.RelabDR.aeval_rootSub_lamA <;> assumption)
end _root_.GlobalTheory.T
