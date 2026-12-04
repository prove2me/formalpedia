-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.heis_quasi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:52:27.875902+00:00
-- url     : https://prove2.me/submissions/7482da1e-e8c3-4ceb-a7c7-8ec70be7e2fe

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_c3.hex_d9.Thm_Formalism_IndefR_Fin_symplOH_add_left
import Theorems.hex_5a.hex_45.Thm_Formalism_IndefR_Fin_symplOH_add_right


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
theorem _root_.solution {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (w₀ : WO S T)
    (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (w : WO S T) :
    heisO ψ S T w₀ f (ratW T S γ + w) = ψ (-(symplOH S T (ratW T S γ) w)) * heisO ψ S T w₀ f w := by
  show ψ (symplOH S T (ratW T S γ + w) w₀) * f (ratW T S γ + w + w₀) =
    ψ (-(symplOH S T (ratW T S γ) w)) * (ψ (symplOH S T w w₀) * f (w + w₀))
  rw [add_assoc, hf.quasi, Fin.symplOH_add_left, Fin.symplOH_add_right, ← mul_assoc, ← AddChar.map_add_eq_mul,
    ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  abel
end Formalism.IndefR.Fock.DRho
