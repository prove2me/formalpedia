-- Prove2me | solution 1 for GlobalTheory.lowK_sub_single_and_sqrt_ckv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:50.478312+00:00
-- url     : https://prove2.me/submissions/3b3f9c89-73b7-493e-b834-0f1510964393

import Mathlib
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LowKSubSingleSqrtCkvLe
import Theorems.hex_0e.hex_7b.Thm_GlobalTheory_LowCasShift_rhoN_bd
import Theorems.hex_ae.hex_78.Thm_GlobalTheory_LowCasShift_nsq_sub_single
import Theorems.hex_bb.hex_63.Thm_GlobalTheory_LowCasShift_nsq_rhoC_le
import Theorems.hex_fa.hex_10.Thm_GlobalTheory_LowCasShift_sq_le_nsq
import Theorems.hex_c5.hex_3a.Thm_GlobalTheory_LowCasShift_sqrt_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
open GlobalTheory
open LowCasShift
namespace GlobalTheory
theorem _root_.solution :
    ∀ (n kk : ℕ) (ε : Fin n → Bool) (μ : Fin n → ℝ) (bv : ℝ) (s : Fin n), Shape ε kk μ bv →
      lowK ε (μ - Pi.single s 1) = lowK ε μ - Pi.single s 1 ∧
      Real.sqrt (ckv ε (lowK ε μ)) + Real.sqrt n ≤
        Real.sqrt (ckv ε (lowK ε (μ - Pi.single s 1))) + 8 * n := by
  intro n kk ε μ bv s h
  obtain ⟨hk1, hk2, -, hc, hnode, hb⟩ := h
  refine ⟨by unfold lowK; abel, ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have h37 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ hn1 (by norm_num)
  have h13 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 3 by norm_num)
  have hX : ckv ε (lowK ε μ) = nsq (μ + rhoN ε) - nsq (rhoC ε) := by
    unfold ckv lowK; congr 2; abel
  have hY : ckv ε (lowK ε (μ - Pi.single s 1))
      = nsq (μ + rhoN ε) - 2 * (μ s + rhoN ε s) + 1 - nsq (rhoC ε) := by
    have : lowK ε (μ - Pi.single s 1) + rhoC ε = (μ + rhoN ε) - Pi.single s 1 := by
      unfold lowK; abel
    unfold ckv
    rw [this, nsq_sub_single]; rfl
  have hs : μ s ≤ bv / 8 + bv / 100 := by
    by_cases hsk : s.val + 1 < kk
    · exact (hc s hsk).2.2
    · have := (hnode s (by omega)).2
      linarith
  have hNs := (rhoN_bd ε s).2
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl := (hnode l (by show kk ≤ n - 1 + 1; omega)).2
  have hNl := (rhoN_bd ε l).2
  have hsq := sq_le_nsq (μ + rhoN ε) l
  have hC := nsq_rhoC_le ε
  have hneg : (μ + rhoN ε) l ≤ -(9 / 10 * bv) := by
    show μ l + rhoN ε l ≤ _
    linarith
  have hb4 : 4 ≤ bv := by linarith
  have hbig : (9 / 10 * bv) ^ 2 ≤ (μ + rhoN ε) l * (μ + rhoN ε) l := by nlinarith
  have hXl : (bv / 2) ^ 2 ≤ ckv ε (lowK ε μ) := by
    rw [hX]; nlinarith
  have hstep := sqrt_step hb4 hXl (Y := ckv ε (lowK ε (μ - Pi.single s 1))) (by rw [hX, hY]; linarith)
  have hsn : Real.sqrt n ≤ n := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  linarith
end GlobalTheory
