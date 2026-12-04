-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jd_actA_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:36.517411+00:00
-- url     : https://prove2.me/submissions/7a261d00-7eb1-46cc-9c42-9b2767f92a54

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (x : M.Ty P → MA.SmQ P.r P.TT) : MA.actA P 0 x = 0 := by
  funext π
  show ∑ π', ((0 : MA.A P (MA.DQ P)) π π').1 (x π') = 0
  exact Finset.sum_eq_zero fun _ _ => rfl
end Formalism.FourierDecayAlt.P.CutMP
