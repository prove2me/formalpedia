-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.comap_finPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:38.100367+00:00
-- url     : https://prove2.me/submissions/ff0dddf9-3e84-433a-8cee-a9d14e767552

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_d9.hex_c3.Thm_GlobalTheory_ClassRegroup_finG_finPt
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
namespace GlobalTheory.ClassRegroup
theorem _root_.solution (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) :
    (K.comap (finG V)).comap (finPt V) = K.comap (Lev.finE V) := by
  ext g
  rw [Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.mem_comap, finG_finPt]
end GlobalTheory.ClassRegroup
