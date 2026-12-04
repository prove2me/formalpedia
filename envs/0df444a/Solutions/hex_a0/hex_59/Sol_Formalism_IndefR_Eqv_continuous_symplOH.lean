-- Prove2me | solution 1 for Formalism.IndefR.Eqv.continuous_symplOH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:36.929899+00:00
-- url     : https://prove2.me/submissions/3fa3f587-63a7-48b2-bc96-5e9343093489

import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
import Theorems.hex_6f.hex_94.Thm_Formalism_IndefR_Eqv_continuous_trace
import Theorems.hex_1e.hex_c3.Thm_Formalism_IndefR_Eqv_continuous_hO
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace Formalism.IndefR.Eqv
theorem _root_.solution : Continuous fun p : WO S T × WO S T => symplOH S T p.1 p.2 := by
  have h1 : Continuous fun p : WO S T × WO S T => symplO S T p.1 p.2 :=
    continuous_trace.comp (continuous_const.mul continuous_hO)
  exact continuous_const.mul h1
end Formalism.IndefR.Eqv
