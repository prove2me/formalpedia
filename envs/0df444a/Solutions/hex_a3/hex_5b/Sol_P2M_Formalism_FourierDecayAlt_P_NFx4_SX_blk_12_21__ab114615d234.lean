-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21__ab114615d234
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:20:42.997719+00:00
-- url     : https://prove2.me/submissions/46474875-1567-482d-a95f-01fc63fc4f89

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_31.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_upper_right
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_2b.hex_0b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_upper_right
import Theorems.hex_54.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_lower_left
import Theorems.hex_2d.hex_69.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_12_21
import Theorems.hex_28.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_Pj
import Theorems.hex_f3.hex_b3.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lower_diagonal
import Theorems.hex_15.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_upper_diagonal
import Theorems.hex_43.hex_25.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_lower_sum_zero
import Theorems.hex_c6.hex_83.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_kkZ
import Theorems.hex_26.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_upper_sum_zero
import Theorems.hex_12.hex_37.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lowering_gamma
import Theorems.hex_77.hex_08.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_upper_lower_diagonal_product
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
theorem _root_.solution (u v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.QQ u 0 1 * d.QQ v 1 0) * Pj d.κ ρ =
      (M.xC P ρ u * M.xC P ρ v) • (d.L.GG * d.L.m0 u * d.L.GG * d.L.l0 v * Pj d.κ ρ) +
      (∑ m ∈ Icc 1 (P.k - 1), M.xEx P {m} ρ u * M.xEx P {m} ρ v * ((M.Nrm P m ρ : ℝ) : ℂ)) • Pj d.κ ρ := by
  rw [normal_form_upper_right, normal_form_lower_left]
  simp only [add_mul, mul_add]
  have z1 : Pj d.κ ρ * (d.L.GG * d.x u * d.L.m0 u * d.weightedSumBis v) * Pj d.κ ρ = 0 := by
    rw [show Pj d.κ ρ * (d.L.GG * d.x u * d.L.m0 u * d.weightedSumBis v) * Pj d.κ ρ =
      (Pj d.κ ρ * (d.L.GG * d.x u * d.L.m0 u)) * d.weightedSumBis v * Pj d.κ ρ by simp only [mul_assoc],
      comm_Pj hd (kappa_commute_upper_diagonal hd · u), mul_assoc, mul_assoc, ← mul_assoc (Pj d.κ ρ), projection_lower_sum_zero hd, mul_zero]
  have z2 : Pj d.κ ρ * (d.S12 u * (d.L.GG * d.x v * d.L.l0 v)) * Pj d.κ ρ = 0 := by
    rw [show Pj d.κ ρ * (d.S12 u * (d.L.GG * d.x v * d.L.l0 v)) * Pj d.κ ρ =
      Pj d.κ ρ * d.S12 u * ((d.L.GG * d.x v * d.L.l0 v) * Pj d.κ ρ) by simp only [mul_assoc],
      ← comm_Pj hd (kappa_commute_lower_diagonal hd · v), ← mul_assoc, projection_upper_sum_zero hd, zero_mul]
  rw [z1, z2, add_zero, zero_add, upper_lower_diagonal_product hd, Q.NFData.x, Q.NFData.x, Pj_kkZ hd (kappa_commute_lowering_gamma hd · u v), blk_12_21 hd,
    Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hd.nrm m hm, kap_Pj, smul_smul]
end Formalism.FourierDecayAlt.P.NFx4.SX
