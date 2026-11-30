-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.blk_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:53:47.187629+00:00
-- url     : https://prove2.me/submissions/f38230c0-5182-471e-8bcf-c1d8a7025d62

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_kcomm
import Theorems.hex_54.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_lower_left
import Theorems.hex_f3.hex_b3.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lower_diagonal
import Theorems.hex_c1.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSk
import Theorems.hex_79.hex_97.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_sum2
import Theorems.hex_28.hex_6b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_term_upup
import Theorems.hex_79.hex_9f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_not_off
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
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ ρ'' : M.Ty P} (hσ : Off (ee l + ee j) ρ ρ'')
include hl hj hjl hσ
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {τl τj : M.Ty P} (hτl : M.Up P l ρ τl) (hτj : M.Up P j ρ τj) (u v : ℂ) :
    Pj d.κ ρ'' * (d.QQ u 1 0 * d.QQ v 1 0) * Pj d.κ ρ =
      (M.xEx P {l} ρ v * M.xEx P {j} τl u) • (Pj d.κ ρ'' * (d.SS j * d.SS l) * Pj d.κ ρ) +
      (M.xEx P {j} ρ v * M.xEx P {l} τj u) • (Pj d.κ ρ'' * (d.SS l * d.SS j) * Pj d.κ ρ) := by
  rw [normal_form_lower_left, normal_form_lower_left]
  simp only [add_mul, mul_add]
  have z1 : Pj d.κ ρ'' * (d.L.GG * d.x u * d.L.l0 u * (d.L.GG * d.x v * d.L.l0 v)) * Pj d.κ ρ = 0 :=
    supp_kcomm hd (fun f => (kappa_commute_lower_diagonal hd f u).mul_right (kappa_commute_lower_diagonal hd f v)) ρ ρ''
      (comm_not_off hd hl hj hjl hσ (Or.inl (by simp)))
  have z2 : Pj d.κ ρ'' * (d.L.GG * d.x u * d.L.l0 u * d.weightedSumBis v) * Pj d.κ ρ = 0 := by
    unfold Q.NFData.weightedSumBis; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine supp_mul d.κ (supp_kcomm hd (kappa_commute_lower_diagonal hd · u)) (supp_SSk hd i _) ρ ρ'' (comm_not_off hd hl hj hjl hσ ?_)
    by_cases hi : i = l
    · subst hi; right; simp [ee, hjl]
    · left; simp [ee, Ne.symm hi]
  have z3 : Pj d.κ ρ'' * (d.weightedSumBis u * (d.L.GG * d.x v * d.L.l0 v)) * Pj d.κ ρ = 0 := by
    unfold Q.NFData.weightedSumBis; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine supp_mul d.κ (supp_SSk hd i _) (supp_kcomm hd (kappa_commute_lower_diagonal hd · v)) ρ ρ'' (comm_not_off hd hl hj hjl hσ ?_)
    by_cases hi : i = l
    · subst hi; right; simp [ee, hjl]
    · left; simp [ee, Ne.symm hi]
  rw [z1, z2, z3, zero_add, zero_add, zero_add]
  unfold Q.NFData.weightedSumBis
  simp only [Finset.mul_sum, Finset.sum_mul]
  have zz : ∀ m ∈ Icc 1 (P.k - 1), ∀ i ∈ Icc 1 (P.k - 1), ¬ ((i = j ∧ m = l) ∨ (i = l ∧ m = j)) →
      Pj d.κ ρ'' * (d.SS i * d.κ (fun ρ => M.xEx P {i} ρ u) * (d.SS m * d.κ (fun ρ => M.xEx P {m} ρ v))) *
        Pj d.κ ρ = 0 := by
    intro m _ i _ hn
    refine supp_mul d.κ (supp_SSk hd i _) (supp_SSk hd m _) ρ ρ'' (comm_not_off hd hl hj hjl hσ ?_)
    simp only [Pi.add_apply, Pi.zero_apply, ee]
    by_contra hc; push Not at hc; obtain ⟨h1, h2⟩ := hc
    apply hn; split_ifs at h1 h2 <;> simp_all <;> omega
  rw [sum2 _ _ hj hl hjl zz, term_upup hd hτl, term_upup hd hτj]
end Formalism.FourierDecayAlt.P.NFx4.SX
