-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.term_21_12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:06:39.639452+00:00
-- url     : https://prove2.me/submissions/7c9cabe4-ceed-42b1-9034-0d43983767e6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_49.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_up_of_off
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_02.hex_39.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_neg
import Theorems.hex_45.hex_b5.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_P_SS_P
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_3a.hex_36.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_single
import Theorems.hex_8b.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_none
import Theorems.hex_01.hex_ed.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ee_ne
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
theorem _root_.solution (Y Y' : ℂ) (ρ : M.Ty P) (i m : ℕ) (hi : i ∈ Icc 1 (P.k - 1)) (hm : m ∈ Icc 1 (P.k - 1)) :
    Pj d.κ ρ * (d.SS i * d.κ (fun ρ => M.xEx P {i} ρ Y) * (d.κ (fun ρ => M.xEx P {m} ρ Y') * star (d.SS m))) *
      Pj d.κ ρ = if i = m then
        (if h : ∃ τ, M.Up P m τ ρ then M.xEx P {m} h.choose Y * M.xEx P {m} h.choose Y' else 0) •
          (d.SS m * star (d.SS m) * Pj d.κ ρ) else 0 := by
  have e : Pj d.κ ρ * (d.SS i * d.κ (fun ρ => M.xEx P {i} ρ Y) * (d.κ (fun ρ => M.xEx P {m} ρ Y') *
      star (d.SS m))) * Pj d.κ ρ =
      Pj d.κ ρ * d.SS i * (d.κ (fun ρ => M.xEx P {i} ρ Y) * d.κ (fun ρ => M.xEx P {m} ρ Y') *
        (star (d.SS m) * Pj d.κ ρ)) := by simp only [mul_assoc]
  rw [e]
  by_cases h : ∃ τ, M.Up P m τ ρ
  · have hτ := h.choose_spec
    set τ := h.choose
    have hs : star (d.SS m) * Pj d.κ ρ = Pj d.κ τ * star (d.SS m) * Pj d.κ ρ :=
      left_single hd (supp_SSs hd m) (off_neg (off_of_up hτ))
    have e2 : d.κ (fun ρ => M.xEx P {i} ρ Y) * d.κ (fun ρ => M.xEx P {m} ρ Y') * (Pj d.κ τ * star (d.SS m) * Pj d.κ ρ)
        = (M.xEx P {i} τ Y * M.xEx P {m} τ Y') • (Pj d.κ τ * star (d.SS m) * Pj d.κ ρ) := by
      rw [← map_mul, ← mul_assoc, ← mul_assoc, kap_Pj]; simp only [Pi.mul_apply, smul_mul_assoc]
    rw [hs, e2, mul_smul_comm, show Pj d.κ ρ * d.SS i * (Pj d.κ τ * star (d.SS m) * Pj d.κ ρ) =
      Pj d.κ ρ * d.SS i * Pj d.κ τ * star (d.SS m) * Pj d.κ ρ by simp only [mul_assoc], P_SS_P hd]
    by_cases him : i = m
    · subst him
      rw [if_pos hτ, if_pos rfl, dif_pos h]
      congr 1
      rw [show d.SS i * Pj d.κ τ * star (d.SS i) * Pj d.κ ρ = d.SS i * (Pj d.κ τ * star (d.SS i) * Pj d.κ ρ) by
        simp only [mul_assoc], ← hs, ← mul_assoc]
    · rw [if_neg (fun h1 => him (ee_ne hm hi (off_of_up hτ) (off_of_up h1))), if_neg him]; simp
  · have hs : star (d.SS m) * Pj d.κ ρ = 0 := left_none hd (supp_SSs hd m) (fun τ hτ => h ⟨τ, by
      have := off_neg hτ; rw [neg_neg] at this; exact up_of_off this⟩)
    rw [hs]; split_ifs <;> simp
end Formalism.FourierDecayAlt.P.NFx4.SX
