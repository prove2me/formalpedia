-- Prove2me | solution 1 for Formalism.IndefR.Fin.norm_theta_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:51.281933+00:00
-- url     : https://prove2.me/submissions/35577285-d139-493c-80e8-ca4dacde68fb

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_55.hex_dc.Thm_Formalism_IndefR_Fin_psi_norm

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
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {f : MO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (a : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (z : MO S T) : ‖f (ratW T S a + z)‖ = ‖f z‖ := by
  rw [hf.1 a z, norm_mul, psi_norm hψ, one_mul]
end Formalism.IndefR.Fin
