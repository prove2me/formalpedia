-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.ssMixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:22:22.003612+00:00
-- url     : https://prove2.me/submissions/426ba2bd-e1c3-4b8a-b4f0-26bb1922a552

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_9c.hex_c5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_diagonal
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_49.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_up_of_off
import Theorems.hex_e4.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_comp
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_cb.hex_7e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SS
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_3a.hex_36.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_single
import Theorems.hex_8b.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_none
import Theorems.hex_b0.hex_21.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ext_right
import Theorems.hex_9a.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_diagonal
import Theorems.hex_07.hex_83.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xC_root
import Theorems.hex_31.hex_72.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_GGx
import Theorems.hex_a3.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rtt_ent
import Theorems.hex_22.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_box_down
import Theorems.hex_4f.hex_62.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_congr
import Theorems.hex_14.hex_4a.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_mixed1
import Theorems.hex_4e.hex_69.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_mixed2
import Theorems.hex_46.hex_bf.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_mixed_scalar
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
    (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l) : star (d.SS l) * d.SS j = d.SS j * star (d.SS l) := by
  refine ext_right hd fun ρ => ?_
  have s1 : Supp d.κ (ee j + -ee l) (star (d.SS l) * d.SS j) := supp_mul d.κ (supp_SSs hd l) (supp_SS hd j)
  have s2 : Supp d.κ (-ee l + ee j) (d.SS j * star (d.SS l)) := supp_mul d.κ (supp_SS hd j) (supp_SSs hd l)
  by_cases hex : ∃ σ, Off (ee j + -ee l) ρ σ
  · obtain ⟨σ, hσ⟩ := hex
    obtain ⟨τ, hτ⟩ := box_down hσ hl (by simp [ee, Ne.symm hjl])
    have hfun : ee l + (ee j + -ee l) = ee j := by
      funext m; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have hτσ : M.Up P j τ σ := up_of_off (off_congr (off_comp (off_of_up hτ) hσ) hfun)
    rw [left_single hd s1 hσ, left_single hd s2 (off_congr hσ (add_comm _ _))]
    obtain ⟨hαβ, hα, huv⟩ := mixed_scalar hP hl hj hjl hτ hτσ
    have e := congrArg (fun X => Pj d.κ σ * X * Pj d.κ ρ) (rtt_ent d hS (-(M.rho P σ l : ℂ)) (-(M.rho P σ j : ℂ)) 0 1 1 0)
    have ea : ∀ (Y : ℂ) (X : A), Pj d.κ σ * (d.QQ Y 1 1 * X) * Pj d.κ ρ = Pj d.κ σ * d.QQ Y 1 1 * X * Pj d.κ ρ := by
      intro Y X; simp only [mul_assoc]
    rw [mul_sub, sub_mul, ea, ea, normal_form_diagonal, normal_form_diagonal, Pj_GGx hd, Pj_GGx hd, xC_root σ hl, xC_root σ hj] at e
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, blk_mixed1 hd hl hj hjl hσ, blk_mixed2 hd hl hj hjl hσ hτ,
      ← hαβ] at e
    simp only [zero_smul, zero_mul, sub_zero] at e
    rw [← smul_sub, smul_smul, smul_eq_zero] at e
    rcases e with h | h
    · exact absurd h (mul_ne_zero huv hα)
    · exact sub_eq_zero.1 h
  · simp only [not_exists] at hex
    rw [left_none hd s1 hex, left_none hd s2 (fun σ h => hex σ (off_congr h (add_comm _ _)))]
end Formalism.FourierDecayAlt.P.NFx4.SX
