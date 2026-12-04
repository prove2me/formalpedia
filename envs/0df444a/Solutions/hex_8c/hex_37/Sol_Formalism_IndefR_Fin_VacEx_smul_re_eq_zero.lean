-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.smul_re_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:18.668486+00:00
-- url     : https://prove2.me/submissions/802cacb9-1c1f-4a3d-80e8-25fb3b647e78

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA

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
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (a : AE D) (ha : infPart D a = 0) (r : WO S T) (hr : ∀ i j, finPart D (r i j) = 0) :
    a • r = 0 := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  refine Fock.DRho.eq_zero_of_parts D _ ?_ ?_
  · rw [map_mul, ha, zero_mul]
  · rw [map_mul, hr i j, mul_zero]
end Formalism.IndefR.Fin.VacEx
