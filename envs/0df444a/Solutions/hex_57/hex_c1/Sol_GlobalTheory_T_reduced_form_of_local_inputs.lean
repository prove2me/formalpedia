-- Prove2me | solution 1 for GlobalTheory.T.reduced_form_of_local_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:54:18.478552+00:00
-- url     : https://prove2.me/submissions/b4a4a92e-48c6-4f08-aa6c-c248e811c241

import Mathlib
import Definitions.hex_93.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedFormOfLocalInputs
import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_0c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedFormOfLocalInputsStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e1.hex_b5.Thm_GlobalTheory_PtSt_reducedMultiplicity_of_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7), GlobalTheory.NRows.Inputs hL D → GlobalTheory.NRows.Rows D → SumRepresentations.ReducedMultiplicityStatement D := by
  first | exact @GlobalTheory.PtSt.reducedMultiplicity_of_rows | exact GlobalTheory.PtSt.reducedMultiplicity_of_rows | (intros; apply GlobalTheory.PtSt.reducedMultiplicity_of_rows <;> assumption)
end _root_.GlobalTheory.T
