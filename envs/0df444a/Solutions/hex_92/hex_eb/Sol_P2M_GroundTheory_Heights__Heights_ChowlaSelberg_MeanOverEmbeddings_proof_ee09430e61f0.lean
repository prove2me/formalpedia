-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_MeanOverEmbeddings_proof_ee09430e61f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:27:23.602769+00:00
-- url     : https://prove2.me/submissions/19b5254d-94c5-41f5-96d4-18242198737d

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
import Theorems.hex_63.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_eq_679a4f313612
import Theorems.hex_fd.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_scaleLattice_mul_81eca4443b1c
import Theorems.hex_05.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_eq_spanSingleton_mul_inv_2f567e51cd76
import Theorems.hex_d2.hex_83.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_logPeriod_idealInv_mul_063ba12ca1ec
import Theorems.hex_c0.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_sum_log_norm_discrRatio_e0b73f8b01b0
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Global_Elliptic_exists_lattice_mul
import Theorems.hex_57.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PeriodLatticeCM_proof_b4027bd7b5fa
import Theorems.hex_c2.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_isTotallyComplex_9795ac84bba5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace MeanOverEmbeddings
theorem _root_.solution {S : PrimeDiscriminant K} {F : CMFamily K}
    (hScale : PhScale.Statement) (hConj : WConjugate.Statement S F) (hIdeal : WIdeal.Statement S)
    (hArea : IdealInvArea.Statement S) :
    MeanOverEmbeddings.Statement S F := by
  have := S.isTotallyComplex
  have hCM := PeriodLatticeCM.proof S F
  have hK : finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  intro 𝔟
  obtain ⟨x, 𝔞, h𝔟⟩ := exists_eq_spanSingleton_mul_inv 𝔟
  obtain ⟨hsum, hne⟩ := sum_log_norm_discrRatio hConj hIdeal hCM 𝔞
  have hx : x ≠ 0 := by
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero, zero_mul] at h𝔟
    exact Units.ne_zero 𝔟 h𝔟
  have hs : ∀ s : F.k →+* ℂ,
      logPeriod (idealLattice (F.restrict s) 𝔟 * F.periodLattice s) =
        logPeriod (F.periodLattice s) - Real.log (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) +
          (1 / 6) * Real.log ‖discrRatio (F.restrict s) (F.periodLattice s)
            (FractionalIdeal.mk0 K 𝔞)‖ := by
    intro s
    obtain ⟨L, hL, hE⟩ := hCM s
    obtain ⟨L', hL', -⟩ := exists_lattice_mul (F.restrict s) hK L hE (FractionalIdeal.mk0 K 𝔞)
    have hne' := hne s
    rw [hL] at hne' ⊢
    rw [h𝔟, idealLattice_spanSingleton_mul_eq, scaleLattice_mul, ← hL',
      hScale L' _ ((map_ne_zero _).2 hx), hL']
    exact logPeriod_idealInv_mul hArea (F.restrict s) L hE 𝔞 hne'
  unfold embMean
  rw [Finset.sum_congr rfl fun s _ ↦ hs s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  ring
end MeanOverEmbeddings
end GroundTheory.Heights₂.Heights.ChowlaSelberg
