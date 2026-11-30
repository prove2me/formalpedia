-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SkewHermitianParts.lie_inWb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:30:35.721714+00:00
-- url     : https://prove2.me/submissions/f3bd2eb6-38b3-4819-965b-0d9e6f8a1a30

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Theorems.hex_df.hex_11.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_herm_zero_right
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_e3.hex_ed.Thm_Formalism_FourierDecayAlt_P_Qx8_coord_e
import Theorems.hex_98.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx8_coord_es
import Theorems.hex_90.hex_8b.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_iff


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
open Formalism.FourierDecayAlt.P.SkewHermitianParts
open AnisotropicColumnSums
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SkewHermitianParts
theorem _root_.solution {X : Mx k r} (hX : inLieLev k r (Fin.last r) X) (v : Fin (2 * r + k + 1) → ℂ) :
    inWb k r (X *ᵥ v) := by
  rw [Qx8.inWb_iff]
  intro c
  have hc := hX.2 c (by simp)
  constructor
  · rw [← Qx8.coord_e (X *ᵥ v) c, skew hX.1, hc.2, herm_zero_right, neg_zero]
  · rw [← Qx8.coord_es (X *ᵥ v) c, skew hX.1, hc.1, herm_zero_right, neg_zero]
end Formalism.FourierDecayAlt.P.SkewHermitianParts
