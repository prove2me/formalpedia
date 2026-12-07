-- Prove2me | solution 1 for GlobalTheory.T.deRham_potSemistable_of_matrix_monodromy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:41:44.577194+00:00
-- url     : https://prove2.me/submissions/2e2bccab-feda-4c1e-9ac9-b7ca361d4ac2

import Mathlib
import Definitions.hex_45.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPotSemistableOfMatrixMonodromy
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPotSemistableOfMatrixMonodromyStatement
import Theorems.hex_8c.hex_ea.Thm_GlobalTheory_PMon_FromMat_deRhamPotSemistable_of_matThm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : MatThm → GlobalTheory.Published.DeRhamPotSemistable := by
  first | exact @GlobalTheory.PMon.FromMat.deRhamPotSemistable_of_matThm | exact GlobalTheory.PMon.FromMat.deRhamPotSemistable_of_matThm | (intros; apply GlobalTheory.PMon.FromMat.deRhamPotSemistable_of_matThm <;> assumption)
end _root_.GlobalTheory.T
