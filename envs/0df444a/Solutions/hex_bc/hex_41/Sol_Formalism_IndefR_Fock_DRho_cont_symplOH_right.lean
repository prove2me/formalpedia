-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.cont_symplOH_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:02:01.240954+00:00
-- url     : https://prove2.me/submissions/159cb3c6-b110-42d4-b3ae-786fa76f66a8

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_6c.hex_db.Thm_Formalism_IndefR_Fock_DRho_cont_cA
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (S T : HSp D) (x : WO S T) : Continuous fun y : WO S T => symplOH S T x y := by
  have hh : Continuous fun y : WO S T => hO S T x y := by
    unfold hO
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => ?_
    refine (((continuous_const.mul ?_).mul continuous_const).mul continuous_const)
    exact cont_cA.comp ((continuous_apply b).comp (continuous_apply c))
  have htr : Continuous (Algebra.trace (AF D.host.F) (AE D)) := IsModuleTopology.continuous_of_linearMap _
  unfold symplOH symplO
  exact continuous_const.mul (htr.comp (continuous_const.mul hh))
end Formalism.IndefR.Fock.DRho
