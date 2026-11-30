-- Prove2me | solution 1 for MassDataIdxSteps.latBasisAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:37.310176+00:00
-- url     : https://prove2.me/submissions/db4d2184-87b8-4359-be78-0b2be0dbdeb5

import Mathlib
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
import Theorems.hex_bb.hex_98.Thm_MassDataIdxSteps_approx_of
import Theorems.hex_a0.hex_a9.Thm_MassDataIdxSteps_denom_holds
import Theorems.hex_f4.hex_fe.Thm_MassDataIdxSteps_denseF_holds
import Theorems.hex_90.hex_05.Thm_MassDataIdxSteps_epsLat_holds
import Theorems.hex_ae.hex_5b.Thm_MassDataIdxSteps_latBasisAll_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.L2.SG.TypedSets Formalism.BasicNotions Formalism.L2.SG.HidaSetting
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) : LatBasisAll X p := by
  apply latBasisAll_of_parts
  · intro θ hθ
    exact denom_holds (X := X) (p := p) (θ := θ) hθ
  · intro θ hθ
    exact approx_of (X := X) (p := p) (θ := θ) hθ (denseF_holds X p) (epsLat_holds X p θ)
end MassDataIdxSteps
