-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.symplOH_smul_right_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:10.430194+00:00
-- url     : https://prove2.me/submissions/71a7ccdb-47f9-4da5-b510-c09c86644c26

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_04.hex_db.Thm_Formalism_IndefR_Fin_VacEx_symplOH_eq
import Theorems.hex_3c.hex_85.Thm_Formalism_IndefR_Fin_VacEx_symplO_smul_right_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
variable {S T}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (c : AE D) (a b : WO S T) :
    symplOH S T a (c • b) = symplOH S T (cA D c • a) b := by
  rw [symplOH_eq, symplOH_eq, symplO_smul_right_adj, smul_comm]
end Formalism.IndefR.Fin.VacEx
