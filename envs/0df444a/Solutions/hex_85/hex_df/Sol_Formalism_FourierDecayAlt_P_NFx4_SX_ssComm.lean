-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.ssComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:22:21.264154+00:00
-- url     : https://prove2.me/submissions/5994a326-45bc-4095-bf6b-1d88e8017128

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_cb.hex_7e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SS
import Theorems.hex_3a.hex_36.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_single
import Theorems.hex_8b.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_none
import Theorems.hex_b0.hex_21.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ext_right
import Theorems.hex_08.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_box_up
import Theorems.hex_4f.hex_62.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_congr
import Theorems.hex_1b.hex_49.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_scalar
import Theorems.hex_9d.hex_af.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_comm
import Theorems.hex_89.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_zero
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
theorem _root_.solution (hP : P.OK) (hS : Wd.IsStart d.QQ (M.qC P)) {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1))
    (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l) :
    d.SS j * d.SS l * (d.κ fun ρ => ((M.rho P ρ j - M.rho P ρ l - 1 : ℝ) : ℂ)) =
      d.SS l * d.SS j * d.κ fun ρ => ((M.rho P ρ j - M.rho P ρ l + 1 : ℝ) : ℂ) := by
  refine ext_right hd fun ρ => ?_
  rw [mul_assoc, kap_Pj, mul_smul_comm, mul_assoc (d.SS l * d.SS j), kap_Pj, mul_smul_comm]
  have s1 : Supp d.κ (ee l + ee j) (d.SS j * d.SS l) := supp_mul d.κ (supp_SS hd j) (supp_SS hd l)
  have s2 : Supp d.κ (ee j + ee l) (d.SS l * d.SS j) := supp_mul d.κ (supp_SS hd l) (supp_SS hd j)
  by_cases hex : ∃ σ, Off (ee l + ee j) ρ σ
  · obtain ⟨σ, hσ⟩ := hex
    obtain ⟨τl, hτl⟩ := box_up hσ hl (by simp [ee, Ne.symm hjl])
    obtain ⟨τj, hτj⟩ := box_up hσ hj (by simp [ee, hjl])
    rw [left_single hd s1 hσ, left_single hd s2 (off_congr hσ (add_comm _ _))]
    obtain ⟨c, hc, h1, h2, h3, h4⟩ := comm_scalar hP hl hj hjl hτl hτj
    set u : ℂ := -(M.rho P ρ l : ℂ)
    set v : ℂ := -(M.rho P ρ j : ℂ)
    have hC : Pj d.κ σ * (d.QQ u 1 0 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 1 0) * Pj d.κ ρ = 0 := by
      rcases comm_zero hd hS σ ρ u v with h | h
      · exact h
      · rcases comm_zero hd hS σ ρ v u with h' | h'
        · rw [← neg_sub, mul_neg, neg_mul, h', neg_zero]
        · exfalso; have : (2 : ℂ) = 0 := by linear_combination -(h + h')
          norm_num at this
    rw [mul_sub, sub_mul, blk_comm hd hl hj hjl hσ hτl hτj, blk_comm hd hl hj hjl hσ hτl hτj, h1, h2, h3, h4] at hC
    have hC' : c • (((M.rho P ρ j - M.rho P ρ l - 1 : ℝ) : ℂ) • (Pj d.κ σ * (d.SS j * d.SS l) * Pj d.κ ρ) -
        ((M.rho P ρ j - M.rho P ρ l + 1 : ℝ) : ℂ) • (Pj d.κ σ * (d.SS l * d.SS j) * Pj d.κ ρ)) = 0 := by
      rw [← hC]; simp only [zero_smul, zero_add, add_zero, smul_sub, smul_smul, mul_neg, neg_smul]; abel
    rcases smul_eq_zero.1 hC' with h | h
    · exact absurd h hc
    · exact sub_eq_zero.1 h
  · simp only [not_exists] at hex
    rw [left_none hd s1 hex, left_none hd s2 (fun σ h => hex σ (off_congr h (add_comm _ _)))]; simp
end Formalism.FourierDecayAlt.P.NFx4.SX
