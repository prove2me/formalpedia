-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.herm_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:30.493149+00:00
-- url     : https://prove2.me/submissions/dae0f18c-9954-4536-9651-c78be621d70e

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_e2.hex_de.Thm_Formalism_FourierDecayAlt_P_QrCap_sig_wI
import Theorems.hex_30.hex_46.Thm_Formalism_FourierDecayAlt_P_QrCap_sgn_wI_cs
import Theorems.hex_f0.hex_bd.Thm_Formalism_FourierDecayAlt_P_Qx8_Hpk_mulVec
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_ed.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_bvec_right
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH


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
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (hgU : g ∈ UH (Hpk k r)) (v : Fin (2 * r + k + 1) → ℂ) (b : Fin k) :
    herm (Hpk k r) v (fr k r g b) = (g⁻¹ *ᵥ v) (wI k r b.castSucc) := by
  unfold fr
  calc herm (Hpk k r) v (g *ᵥ bvec (wI k r b.castSucc))
      = herm (Hpk k r) (g *ᵥ (g⁻¹ *ᵥ v)) (g *ᵥ bvec (wI k r b.castSucc)) := by rw [Qx8.inv_mulVec_uh hgU]
    _ = herm (Hpk k r) (g⁻¹ *ᵥ v) (bvec (wI k r b.castSucc)) := Qx8.herm_UH hgU _ _
    _ = (g⁻¹ *ᵥ v) (wI k r b.castSucc) := by
      rw [Qx8.herm_bvec_right, Qx8.Hpk_mulVec, sig_wI, sgn_wI_cs, one_mul]
end Formalism.FourierDecayAlt.P.QrCap
