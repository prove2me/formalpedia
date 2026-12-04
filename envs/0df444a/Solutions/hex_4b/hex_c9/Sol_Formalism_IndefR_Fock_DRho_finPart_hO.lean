-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.finPart_hO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:08:51.405063+00:00
-- url     : https://prove2.me/submissions/5a40abb1-6a6f-4439-8947-385f5db91bbd

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_b4.hex_b7.Thm_Formalism_IndefR_Fock_DRho_map_hO
import Theorems.hex_84.hex_0c.Thm_Formalism_IndefR_Fock_DRho_finPart_cA_eq_zero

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
variable (S T : HSp D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (a y : WO S T) (hy : ∀ i j, finPart D (y i j) = 0) : finPart D (hO S T a y) = 0 := by
  have e : ((y.map (cA D))ᵀ).map (finPart D) = 0 := by
    ext i j
    exact finPart_cA_eq_zero _ (hy _ _)
  rw [map_hO, e, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
end Formalism.IndefR.Fock.DRho
