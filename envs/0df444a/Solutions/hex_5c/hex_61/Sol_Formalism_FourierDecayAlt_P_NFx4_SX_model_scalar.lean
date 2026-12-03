-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.model_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:24:04.70122+00:00
-- url     : https://prove2.me/submissions/34a0ff16-290d-47d9-a7cf-f4fae6349fb6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_23.hex_41.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_diag_id
import Theorems.hex_1b.hex_84.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_model_hyp
import Theorems.hex_2c.hex_83.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_model_Pj_ne
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_04.hex_5f.Thm_Formalism_FourierDecayAlt_P_level_exists_model
import Theorems.hex_0a.hex_a8.Thm_Formalism_FourierDecayAlt_P_m_curvature_proof
import Theorems.hex_42.hex_1b.Thm_Formalism_FourierDecayAlt_P_model_is_normal_form
import Theorems.hex_5c.hex_38.Thm_Formalism_FourierDecayAlt_P_shift_norm_relation
import Theorems.hex_22.hex_6f.Thm_Formalism_FourierDecayAlt_P_transfer_rtt_entries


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
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hP : P.OK) (ρ : M.Ty P) (u v : ℂ) :
    Cf ρ u v = (u - v) * M.xC P ρ u * M.xC P ρ v * (((2 * M.aC P ρ * P.TT : ℝ) : ℂ) + (1 + u + v) * (P.TT : ℂ)) := by
  obtain ⟨L, hL⟩ := Formalism.FourierDecayAlt.P.level_exists_model P
  have hd := model_hyp P hP L hL
  have hQ : ∀ Y, (dM P L).QQ Y = M.QQr P Y := Formalism.FourierDecayAlt.P.model_is_normal_form P L hL
  have hND : ∀ m ∈ Icc 1 (P.k - 1), (dM P L).SS m * star ((dM P L).SS m) =
      (dM P L).κ fun ρ => ((M.NrmDown P m ρ : ℝ) : ℂ) := fun m hm => (Formalism.FourierDecayAlt.P.shift_norm_relation P hP m hm).2
  have hR : ∀ u v : ℂ, (u - v) • ((dM P L).QQ u 0 1 * (dM P L).QQ v 1 0 - (dM P L).QQ v 1 0 * (dM P L).QQ u 0 1) =
      (dM P L).QQ u 1 1 * (dM P L).QQ v 0 0 - (dM P L).QQ v 1 1 * (dM P L).QQ u 0 0 := by
    intro u v; rw [hQ, hQ]; exact Formalism.FourierDecayAlt.P.transfer_rtt_entries P hP u v 0 1 1 0
  have e := diag_id hd hND hR ρ u v
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, hGi, hn, hns, hT⟩ := hL
  have hcurv := Formalism.FourierDecayAlt.P.m_curvature_proof P
  have hGdef := L.GG_def
  have hY : (dM P L).L.GG * (dM P L).L.GG * ((dM P L).L.nabs * (dM P L).L.nab - (dM P L).L.nab * (dM P L).L.nabs) +
      (1 + u + v) • ((dM P L).L.ζ * (dM P L).L.ζb - (dM P L).L.GG) =
      M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ)) + (1 + u + v) • algebraMap ℂ (M.A P) (P.TT : ℂ) := by
    show L.GG * L.GG * (L.nabs * L.nab - L.nab * L.nabs) + (1 + u + v) • (L.ζ * L.ζb - L.GG) = _
    have eT : L.ζ * L.ζb - L.GG = algebraMap ℂ (M.A P) (P.TT : ℂ) := by rw [hGdef, hT]; abel
    rw [eT, hn, hns, hcurv, hG]
    congr 1
    have c := (Formalism.FourierDecayAlt.P.Mx7.kap_comm_sc P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ)) (M.ggP P.TT)).eq
    have gg : M.ggA P * M.ggiA P = 1 := by rw [← hG, ← hGi]; exact L.GG_GGi
    change M.kap P _ * M.ggA P = M.ggA P * M.kap P _ at c
    calc M.ggA P * M.ggA P * (M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ)) * M.ggiA P * M.ggiA P)
        = M.ggA P * ((M.ggA P * M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ))) * (M.ggiA P * M.ggiA P)) := by
          simp only [mul_assoc]
      _ = M.ggA P * ((M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ)) * M.ggA P) * (M.ggiA P * M.ggiA P)) := by
          rw [← c]
      _ = (M.ggA P * M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ))) * (M.ggA P * M.ggiA P) * M.ggiA P := by
          simp only [mul_assoc]
      _ = (M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ)) * M.ggA P) * 1 * M.ggiA P := by rw [← c, gg]
      _ = M.kap P (fun π => ((2 * M.aC P π * P.TT : ℝ) : ℂ)) * (M.ggA P * M.ggiA P) := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [gg, mul_one]
  rw [hY, add_mul, smul_mul_assoc] at e
  simp only [dM] at e
  rw [kap_Pj, ← Algebra.smul_def, smul_smul, ← add_smul, smul_smul] at e
  have e2 : ((u - v) * M.xC P ρ u * M.xC P ρ v * (((2 * M.aC P ρ * P.TT : ℝ) : ℂ) + (1 + u + v) * (P.TT : ℂ)) - Cf ρ u v) •
      Pj (M.kap P) ρ = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e2 with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (model_Pj_ne P ρ)
end Formalism.FourierDecayAlt.P.NFx4.SX
