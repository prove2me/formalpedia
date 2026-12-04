-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfApxDomAllS_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:13.593709+00:00
-- url     : https://prove2.me/submissions/74f13196-1037-4fa7-8dae-b926d6028e6b

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_59.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtwAsm
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
import Definitions.hex_b1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCutSup
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Theorems.hex_6e.hex_41.Thm_Formalism_FourierDecayAlt_P_CutBP_apx_cutF_fpm
import Theorems.hex_0d.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutBP_cutN_ccle_unif
import Theorems.hex_8e.hex_44.Thm_Formalism_FourierDecayAlt_P_CutBP_cutN_ckOn
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hZ : NFDomZero) (hP : NFDomPtwS) (hU : DominatedL2TruncationBound) : NFApxDomAllS := by
  intro Cb
  obtain ⟨C1, C₁, H1⟩ := hP Cb
  obtain ⟨C2, H2⟩ := hU Cb C₁
  refine ⟨max C1 C2 + 1, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hHS w hw hN ε hε
  obtain ⟨hH, -, hJn⟩ := hHS
  obtain ⟨hχ, hCb, hf, hfA, hth, hN2⟩ := hH
  set X : ℝ := ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3)
    with hX
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ 2 * (P.r : ℝ) + P.k + 1 := by
      have : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ P.k := Nat.cast_nonneg _
      linarith
    have h3 : 1 ≤ (2 * (P.r : ℝ) + P.k + 1) ^ 3 := one_le_pow₀ h1
    have h2 : 0 ≤ (N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 := by positivity
    have h4 : 1 ≤ ((P.r : ℝ) + 1) ^ 4 := one_le_pow₀ (by have : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _; linarith)
    have h5 : 1 ≤ (N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3 := by linarith
    rw [hX]
    nlinarith
  have e : ∀ x : ℝ, x * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 +
      (2 * (P.r : ℝ) + P.k + 1) ^ 3) = x * X := fun x => by rw [hX]; ring
  rw [e] at hth
  have hunif : ∀ m : ℕ, ∃ b : ℝ, ∀ n, B.CCle (A₀ - 1) m (fun g => cutN P.k P.r n g • f g) b := fun m => by
    obtain ⟨bf, hbf⟩ := hfA m
    exact cutN_ccle_unif f A₀ m bf hbf
  have h2 : (max C1 C2 + 1) * X = max C1 C2 * X + X := by ring
  have hyp : ∀ c, c ≤ max C1 C2 → ∀ n : ℕ,
      NFHyp Cb c p (fun g => cutN P.k P.r n g • f g) (A₀ - 1) p₀ χ N := fun c hc n => by
    refine ⟨hχ, hCb, cutN_ckOn hf n, fun m => ?_, ?_, hN2⟩
    · obtain ⟨b, hb⟩ := hunif m
      exact ⟨b, hb n⟩
    · rw [e]
      have h1 : c * X ≤ max C1 C2 * X := mul_le_mul_of_nonneg_right hc (by linarith)
      linarith
  have hyp0 : NFHyp Cb C2 p f A₀ p₀ χ N := by
    refine ⟨hχ, hCb, hf, hfA, ?_, hN2⟩
    rw [e]
    have h1 : C2 * X ≤ max C1 C2 * X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    linarith
  obtain ⟨m, Th, Mb, hMb, hok, hb⟩ := H1 Wp Wq P p p₀ χ Y N w hw hN
  choose hh hhi hhb using fun t => H2 Wp Wq P p f A₀ p₀ χ N hyp0 (Th t) (hok t)
  refine ⟨fun c => Mb * ∑ t, |hh t c|, (integrable_finsetSum Finset.univ fun t _ => (hhi t).abs).const_mul Mb,
    fun n => ?_⟩
  filter_upwards [ae_all_iff.2 fun t => hhb t n] with c hc
  rw [apx_cutF_fpm]
  by_cases hc' : D.IsLocPt (TBB.bigPt P.r c) (P.r + 1) ∧ 0 < TBB.Gp p (TBB.bigPt P.r c)
  · exact le_trans (hb (fun g => cutN P.k P.r n g • f g) (A₀ - 1) (hyp C1 (le_max_left _ _) n) (hJn n) ε hε c hc'.1 hc'.2)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => (hc t).trans (le_abs_self _)) hMb)
  · rw [hZ Wp Wq P p _ w c hc', norm_zero]
    exact mul_nonneg hMb (Finset.sum_nonneg fun t _ => abs_nonneg _)
end Formalism.FourierDecayAlt.P.CutBP
