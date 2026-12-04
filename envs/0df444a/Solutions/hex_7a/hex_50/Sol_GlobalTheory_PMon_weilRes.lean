-- Prove2me | solution 1 for GlobalTheory.PMon.weilRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:34.967106+00:00
-- url     : https://prove2.me/submissions/0ed1d21d-1bed-4ba4-aab2-1b5b65935c83

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_dd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedExtFixedFieldFrobeniusPowDegreeStatement
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRestrictionUnramifiedFrobeniusConjugates
import Theorems.hex_4f.hex_32.Thm_GlobalTheory_PMon_weilRes_of_basis
import Theorems.hex_56.hex_59.Thm_GlobalTheory_T_unramifiedExt_fixedField_frobeniusPow_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
namespace GlobalTheory.PMon
theorem _root_.solution : WeilRes := weilRes_of_basis GlobalTheory.T.unramifiedExt_fixedField_frobeniusPow_degree
end GlobalTheory.PMon
