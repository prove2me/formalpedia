-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.projection_quartic_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:59.154159+00:00
-- url     : https://prove2.me/submissions/f7c3cd7e-63d3-45fa-98b5-087f2c41e393

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_41.hex_1f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_zero
import Theorems.hex_8a.hex_15.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_eq
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_cb.hex_7e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SS
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_kcomm
import Theorems.hex_dc.hex_eb.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_kap
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (Y : ℂ) (ρ : M.Ty P) : Pj d.κ ρ * d.S4 Y * Pj d.κ ρ = 0 := by
  unfold Q.NFData.S4
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_erase] at hj
  refine supp_mul d.κ (supp_mul d.κ (supp_SSs hd l) (supp_SS hd j)) (supp_kcomm hd (kc_kap hd · _)) ρ ρ ?_
  intro h
  have := off_eq h (off_zero.2 rfl) j hj.2
  simp [ee, hj.1] at this
end Formalism.FourierDecayAlt.P.NFx4.SX
