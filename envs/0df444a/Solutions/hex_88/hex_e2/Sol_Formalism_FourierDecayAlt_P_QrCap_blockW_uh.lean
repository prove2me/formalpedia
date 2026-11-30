-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.blockW_uh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:55.137211+00:00
-- url     : https://prove2.me/submissions/84841b11-0ee2-4803-9c97-32e83da5707e

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_3f.hex_bc.Thm_PI_HwUniqW_Hpk_blockW_comm
import Theorems.hex_1b.hex_19.Thm_PI_HwUniqW_blockW_conjTranspose
import Theorems.hex_95.hex_17.Thm_PI_HwUniqW_blockW_mul
import Theorems.hex_c1.hex_49.Thm_PI_HwUniqW_blockW_one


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
theorem _root_.solution {h : Matrix (Fin k) (Fin k) ℂ} (hh : hᴴ * h = 1) :
    PI.UpqRep.blockW k r h ∈ UH (Hpk k r) := by
  have c1 : Hpk k r * PI.UpqRep.blockW k r h = PI.UpqRep.blockW k r h * Hpk k r :=
    PI.HwUniqW.Hpk_blockW_comm (k := k) (r := r) h
  show (PI.UpqRep.blockW k r h)ᴴ * Hpk k r * PI.UpqRep.blockW k r h = Hpk k r
  rw [PI.HwUniqW.blockW_conjTranspose, Matrix.mul_assoc, c1, ← Matrix.mul_assoc, PI.HwUniqW.blockW_mul, hh,
    PI.HwUniqW.blockW_one, Matrix.one_mul]
end Formalism.FourierDecayAlt.P.QrCap
