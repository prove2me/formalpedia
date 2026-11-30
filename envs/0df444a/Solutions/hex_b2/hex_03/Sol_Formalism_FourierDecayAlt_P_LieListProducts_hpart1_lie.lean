-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieListProducts.hpart1_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:19.93473+00:00
-- url     : https://prove2.me/submissions/f296f2fe-ba85-49ff-a09c-151e741f729f

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Theorems.hex_cc.hex_de.Thm_Formalism_FourierDecayAlt_P_LieListProducts_conj_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieListProducts
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.LieListProducts
theorem _root_.solution {X : Mx k r} (hX : InLieW k r z X) : hpart1 (Hpk k r) X = X := by
  unfold hpart1
  rw [conj_lie hX, sub_neg_eq_add, ← two_smul ℂ X, smul_smul]
  norm_num
end Formalism.FourierDecayAlt.P.LieListProducts
