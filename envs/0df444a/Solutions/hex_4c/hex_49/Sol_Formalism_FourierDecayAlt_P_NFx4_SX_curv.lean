-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.curv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:25.131572+00:00
-- url     : https://prove2.me/submissions/7c85dbb0-8a40-4a01-a4c1-f2f4ad0b26b8

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_b0.hex_21.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ext_right
import Theorems.hex_e7.hex_95.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_GGi
import Theorems.hex_a3.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rtt_ent
import Theorems.hex_23.hex_41.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_diag_id
import Theorems.hex_5c.hex_61.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_model_scalar
import Theorems.hex_91.hex_13.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_cI_ne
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
theorem _root_.solution (hP : P.OK) (hS : Wd.IsStart d.QQ (M.qC P))
    (hND : ∀ m ∈ Icc 1 (P.k - 1), d.SS m * star (d.SS m) = d.κ fun ρ => ((M.NrmDown P m ρ : ℝ) : ℂ)) :
    d.L.nabs * d.L.nab - d.L.nab * d.L.nabs =
      (d.κ fun ρ => ((2 * M.aC P ρ * P.TT : ℝ) : ℂ)) * d.L.GGi * d.L.GGi := by
  have hR : ∀ u v : ℂ, (u - v) • (d.QQ u 0 1 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 0 1) =
      d.QQ u 1 1 * d.QQ v 0 0 - d.QQ v 1 1 * d.QQ u 0 0 := fun u v => rtt_ent d hS u v 0 1 1 0
  refine ext_right hd fun ρ => ?_
  have eT : d.L.ζ * d.L.ζb - d.L.GG = algebraMap ℂ A d.L.TT := by rw [d.L.GG_def]; abel
  have key : ∀ u v : ℂ, (u - v) * M.xC P ρ u * M.xC P ρ v ≠ 0 →
      d.L.GG * d.L.GG * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) * Pj d.κ ρ + (1 + u + v) • (d.L.TT • Pj d.κ ρ) =
        ((2 * M.aC P ρ * P.TT : ℝ) : ℂ) • Pj d.κ ρ + (1 + u + v) • ((P.TT : ℂ) • Pj d.κ ρ) := by
    intro u v hc
    have e := diag_id hd hND hR ρ u v
    have e1 : ((u - v) * M.xC P ρ u * M.xC P ρ v) • ((d.L.GG * d.L.GG * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) +
        (1 + u + v) • (d.L.ζ * d.L.ζb - d.L.GG)) * Pj d.κ ρ) = ((u - v) * M.xC P ρ u * M.xC P ρ v) •
        ((((2 * M.aC P ρ * P.TT : ℝ) : ℂ) + (1 + u + v) * (P.TT : ℂ)) • Pj d.κ ρ) := by
      rw [e, model_scalar P hP ρ u v]; exact mul_smul _ _ _
    have e2 := smul_right_injective A hc e1
    rw [eT, add_mul, smul_mul_assoc, ← Algebra.smul_def] at e2
    rw [e2, add_smul, mul_smul]
  have k1 := key (1 * Complex.I) (2 * Complex.I) (by exact_mod_cast cI_ne ρ 1 2 (by norm_num) (by norm_num) (by norm_num))
  have k2 := key (2 * Complex.I) (3 * Complex.I) (by exact_mod_cast cI_ne ρ 2 3 (by norm_num) (by norm_num) (by norm_num))
  have e3 : (2 * Complex.I) • (d.L.TT • Pj d.κ ρ - (P.TT : ℂ) • Pj d.κ ρ) = 0 := by
    linear_combination (norm := module) k2 - k1
  have hX : d.L.TT • Pj d.κ ρ = (P.TT : ℂ) • Pj d.κ ρ := by
    rcases smul_eq_zero.1 e3 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact sub_eq_zero.1 h
  have hK : d.L.GG * d.L.GG * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) * Pj d.κ ρ =
      ((2 * M.aC P ρ * P.TT : ℝ) : ℂ) • Pj d.κ ρ := by
    linear_combination (norm := module) k1 - (1 + 1 * Complex.I + 2 * Complex.I) • hX
  have inv : d.L.GGi * d.L.GGi * (d.L.GG * d.L.GG) = 1 := by
    rw [mul_assoc, ← mul_assoc d.L.GGi d.L.GG, d.L.GGi_GG, one_mul, d.L.GGi_GG]
  rw [show (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) * Pj d.κ ρ =
      d.L.GGi * d.L.GGi * (d.L.GG * d.L.GG * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) * Pj d.κ ρ) by
    rw [← mul_assoc, ← mul_assoc, inv, one_mul], hK]
  have r1 : (d.κ fun ρ => ((2 * M.aC P ρ * P.TT : ℝ) : ℂ)) * d.L.GGi * d.L.GGi * Pj d.κ ρ =
      d.L.GGi * d.L.GGi * ((d.κ fun ρ => ((2 * M.aC P ρ * P.TT : ℝ) : ℂ)) * Pj d.κ ρ) := by
    rw [(kc_GGi hd _).eq, mul_assoc d.L.GGi, (kc_GGi hd _).eq]; simp only [mul_assoc]
  rw [r1, kap_Pj]
end Formalism.FourierDecayAlt.P.NFx4.SX
