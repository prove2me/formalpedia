-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyIntTor.conjE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:24:52.06067+00:00
-- url     : https://prove2.me/submissions/b9f68288-7c8b-484c-8c9a-f96b529e680f

import Mathlib
import Definitions.hex_52.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntTor
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cb.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianCommutation_PRhoRw
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ConjEApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntTor
variable {k r : ℕ}
namespace Formalism.L2.SG.RealObj.EnergyIntTor
theorem _root_.solution {μ : ℂ} (hμ : μ ≠ 0) (x : Mt k r) :
    Matrix.of (conjE (k := k) (r := r) hμ x) = torS μ⁻¹ k r * Matrix.of x * torS μ k r := rfl
end Formalism.L2.SG.RealObj.EnergyIntTor
