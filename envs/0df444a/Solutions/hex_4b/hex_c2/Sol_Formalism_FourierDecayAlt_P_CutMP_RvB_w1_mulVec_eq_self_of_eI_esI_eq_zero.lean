-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.w1_mulVec_eq_self_of_eI_esI_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:56:30.018369+00:00
-- url     : https://prove2.me/submissions/b9233aae-e20c-4191-b2d6-3399689b7414

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e3.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx3_dd_o
import Theorems.hex_8b.hex_ac.Thm_Formalism_FourierDecayAlt_P_Qx3_sw_e
import Theorems.hex_98.hex_ac.Thm_Formalism_FourierDecayAlt_P_Qx3_sw_es
import Theorems.hex_e8.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx3_sw_o
import Theorems.hex_7d.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx3_sw_sw
import Theorems.hex_eb.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx3_tri
import Theorems.hex_f7.hex_35.Thm_Formalism_FourierDecayAlt_P_Qx3_w1_apply
import Theorems.hex_01.hex_52.Thm_PI_IsotropicReflections_sw_e
import Theorems.hex_5f.hex_20.Thm_PI_IsotropicReflections_sw_o
import Theorems.hex_e3.hex_c1.Thm_PI_IsotropicReflections_sw_sw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (b : Fin r) (c : ℂ) (v : Fin (2 * r + k + 1) → ℂ) (h1 : v (eI k r b) = 0)
    (h2 : v (esI k r b) = 0) : Q.w1 k r b c *ᵥ v = v := by
  funext p
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Formalism.FourierDecayAlt.P.Qx3.sw k b p)]
  · rw [Formalism.FourierDecayAlt.P.Qx3.w1_apply, if_pos (Formalism.FourierDecayAlt.P.Qx3.sw_sw b p).symm]
    rcases Formalism.FourierDecayAlt.P.Qx3.tri b p with h | h | ⟨h1', h2'⟩
    · subst h; rw [Formalism.FourierDecayAlt.P.Qx3.sw_e, h2, h1, mul_zero]
    · subst h; rw [Formalism.FourierDecayAlt.P.Qx3.sw_es, h1, h2, mul_zero]
    · rw [Formalism.FourierDecayAlt.P.Qx3.sw_o b h1' h2', Formalism.FourierDecayAlt.P.Qx3.dd_o b c h1' h2', one_mul]
  · intro q _ hq
    have : p ≠ Formalism.FourierDecayAlt.P.Qx3.sw k b q := fun h => hq (by rw [h, Formalism.FourierDecayAlt.P.Qx3.sw_sw])
    rw [Formalism.FourierDecayAlt.P.Qx3.w1_apply, if_neg this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.FourierDecayAlt.P.CutMP.RvB
