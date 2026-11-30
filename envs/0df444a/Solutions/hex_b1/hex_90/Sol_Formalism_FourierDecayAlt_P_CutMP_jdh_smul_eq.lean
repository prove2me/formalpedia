-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jdh_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:33.198027+00:00
-- url     : https://prove2.me/submissions/c176574b-5fe8-496e-9d0d-4477afc58e0a

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (c : ℂ) (a : MA.A P (MA.DQ P)) : c • a = MA.kap P (MA.DQ P) (fun _ => c) * a := by
  rw [Algebra.smul_def, ← (MA.kap P (MA.DQ P)).commutes c]
  rfl
end Formalism.FourierDecayAlt.P.CutMP
