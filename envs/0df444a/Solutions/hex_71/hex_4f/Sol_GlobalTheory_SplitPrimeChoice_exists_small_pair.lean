-- Prove2me | solution 1 for GlobalTheory.SplitPrimeChoice.exists_small_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:52.250797+00:00
-- url     : https://prove2.me/submissions/8f559241-d712-42ac-a5cd-66063f34f091

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_15.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitPrimeChoice
namespace GlobalTheory.SplitPrimeChoice
theorem _root_.solution (P B : Finset ℕ) (f g : ℕ → ℝ) (A T : ℝ) (hT : 0 < T)
    (hB : 2 * (B.card : ℝ) < P.card)
    (hf : (∑ p ∈ P, f p ^ 2) / P.card ≤ A) (hg : (∑ p ∈ P, g p ^ 2) / P.card ≤ A)
    (hA : 4 * A ≤ T ^ 2) : ∃ d ∈ P, d ∉ B ∧ f d ≤ T ∧ g d ≤ T := by
  by_contra hcon
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hP : (0 : ℝ) < P.card := by linarith
  rw [div_le_iff₀ hP] at hf hg
  have h1 : ∀ d ∈ P \ B, T ^ 2 ≤ f d ^ 2 + g d ^ 2 := by
    intro d hd
    obtain ⟨hdP, hdB⟩ := mem_sdiff.1 hd
    by_cases h : f d ≤ T
    · have h' : T < g d := by
        by_contra h'
        exact hcon ⟨d, hdP, hdB, h, not_lt.1 h'⟩
      nlinarith [sq_nonneg (f d)]
    · have h' := not_le.1 h
      nlinarith [sq_nonneg (g d)]
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 : ∑ d ∈ P \ B, (f d ^ 2 + g d ^ 2) ≤ ∑ d ∈ P, (f d ^ 2 + g d ^ 2) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun d _ _ => by positivity)
  rw [sum_add_distrib (s := P)] at h3
  have h4 : (P.card : ℝ) ≤ (P \ B).card + B.card := by
    exact_mod_cast card_le_card_sdiff_add_card
  have h5 : (P.card : ℝ) < 2 * (P \ B).card := by linarith
  have h6 := mul_lt_mul_of_pos_right h5 (pow_pos hT 2)
  nlinarith
end GlobalTheory.SplitPrimeChoice
