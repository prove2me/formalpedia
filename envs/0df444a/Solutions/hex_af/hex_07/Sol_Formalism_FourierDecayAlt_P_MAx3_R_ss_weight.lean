-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.ss_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:46.610184+00:00
-- url     : https://prove2.me/submissions/77145635-3c4c-4b46-b605-715b5fc6d050

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_a5.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pow_le_exp
import Theorems.hex_ef.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_congr
import Theorems.hex_98.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_type
import Theorems.hex_66.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_pos
import Theorems.hex_1d.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_multR_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (x0s x0t q0R : ℝ → ℝ) (ρm L Iw Y : ℝ) (hL2 : 2 < L) (hI : 6 ≤ Iw) (v : List (Letter ℂ S))
    (e1 e0 : Ix S) (hag : ∀ b ∈ v, e1 b.intersection_update_fsHerm_neg_one = e0 b.intersection_update_fsHerm_neg_one)
    (hpos : ∀ b ∈ v, 0 < x0s b.pt.re ∧ 0 < x0s (b.pt.re + 1) ∧ 0 < q0R b.pt.re)
    (hrel : ∀ Z, x0t Z * (Z + ρm) = x0s Z * (Z + ρm + 1))
    (hord : v.Pairwise fun b c => L ≤ b.pt.re - c.pt.re) (hfarY : ∀ b ∈ v, L ≤ Y - b.pt.re)
    (hlen : (v.length : ℝ) ≤ L) (hlenI : (v.length : ℝ) ≤ Iw) (hρfar : ∀ b ∈ v, Iw / 3 ≤ |b.pt.re + ρm + 1|)
    (hρ0 : ∀ b ∈ v, b.pt.re + ρm ≠ 0)
    (hY1 : 0 < x0s (Y + 1)) (hYt : 0 < x0t Y) (hqY : 0 < q0R Y) :
    csR x0t q0R v e1 * (x0t Y * phR v e1 Y) * multR v ρm e1 ^ 2 ≤
      csR x0s q0R v e0 * (q0R Y * psR v Y) / (x0s (Y + 1) * phR v e0 (Y + 1)) *
        (Real.exp 7 * x0t Y * x0s (Y + 1) / q0R Y) := by
  have hL : 2 ≤ L := hL2.le
  have hI0 : 0 < Iw := by linarith
  have hordsep : v.Pairwise fun b c => 2 < |b.pt.re - c.pt.re| :=
    hord.imp fun h => by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨hm0, hm1⟩ := multR_bounds ρm Iw hI v e1 hρfar hlenI

  have htype : csR x0t q0R v e1 * multR v ρm e1 = csR x0s q0R v e1 := by
    apply csR_type x0s x0t q0R (fun b => 1 + sgR (e1 b.intersection_update_fsHerm_neg_one) / (b.pt.re + ρm + 1)) v e1 hordsep
    intro b hb
    have hd : b.pt.re + ρm + 1 ≠ 0 := fun h0 => by
      have := hρfar b hb; rw [h0, abs_zero] at this; linarith
    have hd0 := hρ0 b hb
    obtain ⟨p1, p2, p3⟩ := hpos b hb
    refine ⟨fun he => ⟨?_, p2.ne'⟩, fun he => ?_, ?_⟩
    · have hr := hrel (b.pt.re + 1)
      have hd2 : b.pt.re + 1 + ρm ≠ 0 := by rw [show b.pt.re + 1 + ρm = b.pt.re + ρm + 1 by ring]; exact hd
      simp only [he, sgR, if_true]
      field_simp
      linear_combination hr
    · have he1 : e1 b.intersection_update_fsHerm_neg_one = 1 := by
        rcases Fin.exists_fin_two.1 ⟨e1 b.intersection_update_fsHerm_neg_one, rfl⟩ with h | h
        · exact absurd h he
        · exact h
      have hr := hrel b.pt.re
      simp only [he1, sgR, show (1 : Fin 2) ≠ 0 by decide, if_false]
      field_simp
      linear_combination hr
    · have hfar := hρfar b hb
      have hsg : |sgR (e1 b.intersection_update_fsHerm_neg_one) / (b.pt.re + ρm + 1)| ≤ 1 / 2 := by
        rw [abs_div]
        have : |sgR (e1 b.intersection_update_fsHerm_neg_one)| = 1 := by unfold sgR; split_ifs <;> simp
        rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      intro h0
      rw [abs_le] at hsg
      linarith [hsg.1]
  have hcongr : csR x0s q0R v e1 = csR x0s q0R v e0 := csR_congr x0s q0R v e1 e0 hag
  have hcs : 0 < csR x0s q0R v e0 := csR_pos x0s q0R L hL v e0 hord hpos
  have hph1 := phR_bounds L hL v e1 Y hfarY
  have hph0 := phR_bounds L hL v e0 (Y + 1) fun b hb => by have := hfarY b hb; linarith
  have hps := psR_bounds L hL v Y hfarY
  have e2 : (1 + 2 / L) ^ v.length ≤ Real.exp 2 := pow_le_exp 2 _ L (by linarith) (by norm_num) hlen

  have hL' : csR x0t q0R v e1 * (x0t Y * phR v e1 Y) * multR v ρm e1 ^ 2 =
      csR x0s q0R v e0 * multR v ρm e1 * x0t Y * phR v e1 Y := by
    rw [← hcongr, ← htype]; ring
  rw [hL']
  have hR' : csR x0s q0R v e0 * (q0R Y * psR v Y) / (x0s (Y + 1) * phR v e0 (Y + 1)) *
      (Real.exp 7 * x0t Y * x0s (Y + 1) / q0R Y) =
      csR x0s q0R v e0 * x0t Y * (Real.exp 7 * psR v Y / phR v e0 (Y + 1)) := by
    field_simp
  rw [hR']
  have hp0 : 0 < phR v e0 (Y + 1) := by linarith [hph0.1]
  have key : multR v ρm e1 * phR v e1 Y ≤ Real.exp 7 * psR v Y / phR v e0 (Y + 1) := by
    rw [le_div_iff₀ hp0]
    have he7 : Real.exp 7 = Real.exp 3 * Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    calc multR v ρm e1 * phR v e1 Y * phR v e0 (Y + 1) ≤ Real.exp 3 * Real.exp 2 * Real.exp 2 := by
          apply mul_le_mul (mul_le_mul hm1 (hph1.2.trans e2) (by linarith [hph1.1]) (by positivity))
            (hph0.2.trans e2) hp0.le (by positivity)
      _ ≤ Real.exp 7 * psR v Y := by rw [he7]; exact le_mul_of_one_le_right (by positivity) hps.1
  calc csR x0s q0R v e0 * multR v ρm e1 * x0t Y * phR v e1 Y
      = csR x0s q0R v e0 * x0t Y * (multR v ρm e1 * phR v e1 Y) := by ring
    _ ≤ csR x0s q0R v e0 * x0t Y * (Real.exp 7 * psR v Y / phR v e0 (Y + 1)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
end Formalism.FourierDecayAlt.P.MAx3.R
