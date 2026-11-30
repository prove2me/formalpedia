-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:25:12.737254+00:00
-- url     : https://prove2.me/submissions/cade3704-5e79-440f-8dc4-dcf7cead826f

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_3e.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_Mr_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution (R0 : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ) (v : Fin (r + k) → Fin (2 * r + k + 1) → ℂ)
    (τ : Equiv.Perm (Fin (r + k))) :
    (Mr k r R0 (v ∘ τ)).det = ((Equiv.Perm.sign τ : ℤ) : ℂ) * (Mr k r R0 v).det := by
  rw [Mr_perm, Matrix.det_permute, Equiv.Perm.sign_extendDomain]
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
