-- Prove2me | solution 1 for Formalism.IndefR.Fock.CCR.fockScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:02.061971+00:00
-- url     : https://prove2.me/submissions/ffdbc15e-3545-4099-b988-70a0ab5178dd

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Theorems.hex_2f.hex_d7.Thm_Formalism_IndefR_Fock_CCR_norm_embedding_hostFormConstant_eq
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos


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
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.CCR
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) : 0 < fockScale D τ := by
  unfold fockScale
  have h := Formalism.L2.Theta.xi_zero_im_pos D τ
  rw [norm_embedding_hostFormConstant_eq]
  exact mul_pos two_pos (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos Real.pi_pos) h))
end Formalism.IndefR.Fock.CCR
