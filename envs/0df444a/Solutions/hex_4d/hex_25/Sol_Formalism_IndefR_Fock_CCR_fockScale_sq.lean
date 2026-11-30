-- Prove2me | solution 1 for Formalism.IndefR.Fock.CCR.fockScale_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:17:20.085283+00:00
-- url     : https://prove2.me/submissions/0860ce8e-b514-48e2-9971-9c251b3dca55

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Theorems.hex_2f.hex_d7.Thm_Formalism_IndefR_Fock_CCR_norm_embedding_hostFormConstant_eq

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
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) :
    fockScale D τ ^ 2 = 8 * Real.pi * (tauE D τ D.host.xi0).im := by
  unfold fockScale
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_embedding_hostFormConstant_eq]
  ring
end Formalism.IndefR.Fock.CCR
