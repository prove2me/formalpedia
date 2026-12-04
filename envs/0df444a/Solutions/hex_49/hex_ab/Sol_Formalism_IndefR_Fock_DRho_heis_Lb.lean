-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.heis_Lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:02:32.575486+00:00
-- url     : https://prove2.me/submissions/ef248466-04a0-4a9f-a373-feeab7128323

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_14.hex_63.Thm_Formalism_IndefR_Fock_DRho_psi_Lb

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
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (f : WO S T → ℂ) (x : WO S T) (u : V D T.rank S.rank) :
    heisO ψ S T (Lb D _ _ u) f x = Complex.exp (-(Real.pi : ℂ) * Complex.I * (phR S T x u : ℂ)) * G f x u := by
  show ψ (symplOH S T x (Lb D _ _ u)) * f (x + Lb D _ _ u) = _
  rw [psi_Lb S T hψ x u]
  rfl
end Formalism.IndefR.Fock.DRho
