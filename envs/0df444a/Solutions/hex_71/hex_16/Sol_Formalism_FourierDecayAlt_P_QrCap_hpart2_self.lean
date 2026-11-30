-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.hpart2_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:41:35.532577+00:00
-- url     : https://prove2.me/submissions/e8df6a5f-779b-43d2-afcc-720a53e9ac08

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_03.hex_bb.Thm_Formalism_FourierDecayAlt_P_QrCap_unitB_adj
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_37.hex_1b.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (a : Fin m) :
    hpart2 (Hpk k r) (unitB (Hpk k r) Bs a a) = (-Complex.I) • unitB (Hpk k r) Bs a a := by
  unfold hpart2
  rw [unitB_adj Bs a a, ← two_smul ℂ, smul_smul]
  congr 1
  rw [one_div, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, Complex.inv_I]
end Formalism.FourierDecayAlt.P.QrCap
