-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.coef_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:13.867913+00:00
-- url     : https://prove2.me/submissions/e1d0d84e-dee7-4203-ae34-8259cb42a740

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_f9.hex_94.Thm_Formalism_FourierDecayAlt_P_Qx6_alternating_sign_row
import Theorems.hex_3a.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx6_alternating_sign_column

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {n : ℕ} (s t : Fin (n + 1)) (w x : Fin n) (a b : ℂ) :
    ((((-1 : ℤ) ^ ((s : ℕ) + (t : ℕ)) : ℤ) : ℂ) * a) * ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) * b =
      -((((sg2 s (s.succAbove w) * sg2 (t.succAbove x) t : ℤ)) : ℂ) * (a * b)) := by
  have h1 : ((sg2 s (s.succAbove w) : ℤ) : ℂ) = (-1 : ℂ) ^ ((s : ℕ) + (w : ℕ)) := by
    rw [← alternating_sign_row]; push_cast; rfl
  have h2 : ((sg2 (t.succAbove x) t : ℤ) : ℂ) = -(-1 : ℂ) ^ ((t : ℕ) + (x : ℕ)) := by
    rw [← neg_neg ((sg2 (t.succAbove x) t : ℤ) : ℂ), ← alternating_sign_column]; push_cast; rfl
  rw [Int.cast_mul, h1, h2]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.Qx6
