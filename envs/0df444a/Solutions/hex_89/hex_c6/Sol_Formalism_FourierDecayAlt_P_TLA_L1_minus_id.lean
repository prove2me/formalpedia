-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.minus_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:27.065143+00:00
-- url     : https://prove2.me/submissions/3aa02be0-ce19-4524-9339-bf1f770ef0ed

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution {R : Type*} [Ring R] (e00 e10 e11 K T l0m E lz m10 : R) (h01 : e00 + e11 = 1)
    (k0 : K * e00 = e00 * K) (k3 : K * e11 = e11 * K) (t3 : T * e11 = e11 * T) :
    l0m + K * (e00 * E + e10 * m10 + e11 * (E + T)) - lz =
      (l0m + K * E - lz) + (K * (e10 * m10) + K * T * e11) := by
  have e : K * E = (e00 + e11) * (K * E) := by rw [h01, one_mul]
  rw [mul_add, mul_add, ← mul_assoc K e00, k0, ← mul_assoc K e11, k3, mul_assoc K T e11, t3, ← mul_assoc K e11, k3]
  rw [show e11 = 1 - e00 by rw [← h01]; abel]
  noncomm_ring
end Formalism.FourierDecayAlt.P.TLA.L1
