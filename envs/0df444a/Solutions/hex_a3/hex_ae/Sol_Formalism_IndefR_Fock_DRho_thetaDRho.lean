-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.thetaDRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:58:31.07461+00:00
-- url     : https://prove2.me/submissions/af467775-0d81-438a-8a2c-a8cb4c6c068c

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_44.hex_f3.Thm_Formalism_IndefR_Fock_DRho_hasFDerivAt_G
import Theorems.hex_e4.hex_d4.Thm_Formalism_IndefR_Fock_DRho_hasDerivAt_dRho
import Theorems.hex_58.hex_39.Thm_Formalism_IndefR_Fock_DRho_theta_dRho
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC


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
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (D : D7) : ThetaDRho D := by
  intro ψ θ hψ hθ hLine S T τ z f hf
  obtain rfl := Eqv.eq_thetaC D hθ
  exact ⟨theta_dRho hψ hLine τ z hf, fun x => hasDerivAt_dRho hψ hLine τ z x (hasFDerivAt_G hf x 0).differentiableAt⟩
end Formalism.IndefR.Fock.DRho
