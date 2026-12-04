-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.lp_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:42.036656+00:00
-- url     : https://prove2.me/submissions/8f83870d-a665-4f58-8522-23e6e8a2b595

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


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
open scoped ComplexConjugate ENNReal
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (ω₁ ω₂ : ℂ) (hω : (conj ω₁ * ω₂).im ≠ 0) (A : ℂ → ℂ) (hA : PDDual ω₁ ω₂ A) :
    crystallineComparison.PDOn (crystallineComparison.dualSet (Submodule.span ℤ (Set.range (TBBx5.lp_b ω₁ ω₂ hω))))
      (fun τ : crystallineComparison.V 1 => (Real.pi : ℂ) * A (2 * Real.pi * Complex.I * τ 0)) := by
  intro S c hS
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := TBBx5.lp_ne

  have hinj : Set.InjOn (fun τ : crystallineComparison.V 1 => 2 * Real.pi * Complex.I * τ 0) (S : Set (crystallineComparison.V 1)) := by
    intro x _ y _ hxy
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact mul_left_cancel₀ hne hxy
  have hc : ∀ τ : crystallineComparison.V 1,
      (fun _ : Fin 1 => (2 * Real.pi * Complex.I * τ 0) / (2 * Real.pi * Complex.I)) = τ := by
    intro τ
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact mul_div_cancel_left₀ _ hne
  have key := hA (S.image fun τ : crystallineComparison.V 1 => 2 * Real.pi * Complex.I * τ 0)
    (fun z => c (fun _ => z / (2 * Real.pi * Complex.I))) (by
      intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
      exact (TBBx5.lp_dual ω₁ ω₂ hω τ).1 (hS τ hτ))
  rw [Finset.sum_image hinj] at key
  have e : ∀ τ ∈ S, (∑ σ' ∈ S.image (fun τ : crystallineComparison.V 1 => 2 * Real.pi * Complex.I * τ 0),
      A (2 * Real.pi * Complex.I * τ 0 - σ') * c (fun _ => (2 * Real.pi * Complex.I * τ 0) / (2 * Real.pi * Complex.I)) *
        conj (c (fun _ => σ' / (2 * Real.pi * Complex.I)))) =
      ∑ τ' ∈ S, A (2 * Real.pi * Complex.I * τ 0 - 2 * Real.pi * Complex.I * τ' 0) * c τ * conj (c τ') := by
    intro τ _
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [hc τ, hc τ']
  rw [Finset.sum_congr rfl e] at key
  have e2 : (∑ σ ∈ S, ∑ σ' ∈ S, (Real.pi : ℂ) * A (2 * Real.pi * Complex.I * (σ - σ') 0) * c σ *
      starRingEnd ℂ (c σ')) = (Real.pi : ℂ) * ∑ τ ∈ S, ∑ τ' ∈ S,
        A (2 * Real.pi * Complex.I * τ 0 - 2 * Real.pi * Complex.I * τ' 0) * c τ * conj (c τ') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Pi.sub_apply, mul_sub]
    ring
  rw [e2, Complex.re_ofReal_mul]
  exact mul_nonneg Real.pi_pos.le key
end Formalism.FourierDecayAlt.P.CutBP
