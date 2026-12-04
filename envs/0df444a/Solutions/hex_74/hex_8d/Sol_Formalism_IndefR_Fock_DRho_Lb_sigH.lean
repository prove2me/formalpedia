-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.Lb_sigH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:10.829109+00:00
-- url     : https://prove2.me/submissions/d0b89881-3a81-4479-9b4b-f3adda43509d

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_f8.hex_96.Thm_Formalism_IndefR_Fock_DRho_finPart_Lb
import Theorems.hex_c0.hex_d9.Thm_Formalism_IndefR_Fock_DRho_infPart_Lb_sigH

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
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (c : Mx D m n) (h : ∀ i j, finPart D (c i j) = 0) : Lb D m n (sigH D m n c) = c := by
  ext i j
  rw [← sub_eq_zero]
  apply eq_zero_of_parts D
  · rw [map_sub, infPart_Lb_sigH, sub_self]
  · rw [map_sub, finPart_Lb, h, sub_self]
end Formalism.IndefR.Fock.DRho
