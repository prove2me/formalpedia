-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ContPfM.tds_bus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:21:17.317623+00:00
-- url     : https://prove2.me/submissions/9e642539-fc43-459d-83e6-caacc4f7ff92

import Definitions.hex_02.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Definitions.hex_10.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMContPf
import Theorems.hex_c9.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_bus_eq
import Theorems.hex_55.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPfM_tds_eq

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
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPfM
variable {R : Type*} [Ring R] (a c d : ℕ → R)
variable {a c d}
namespace Formalism.FourierDecayAlt.P.CutMP.ContPfM
theorem _root_.solution (hcd : ∀ i, Commute (c (i + 1)) (d i)) (r : ℕ) :
    tds a c d r r 0 = (bus a c d r).1 ∧ tds a c d r r 1 = (bus a c d r).2 := by
  rw [tds_eq hcd r r le_rfl, tds_eq hcd r r le_rfl, (bus_eq r).1, (bus_eq r).2, Nat.sub_self]
  exact ⟨rfl, rfl⟩
end Formalism.FourierDecayAlt.P.CutMP.ContPfM
