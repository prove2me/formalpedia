-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.exists_col_ops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:12.288675+00:00
-- url     : https://prove2.me/submissions/79f997f1-7f75-445e-b236-830583b9d124

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
import Theorems.hex_a2.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_gramOf_isHermitian
import Theorems.hex_61.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_gramOf_mul
import Theorems.hex_8d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_step
import Theorems.hex_e3.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_pivot_neg
import Theorems.hex_d4.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_pivot_pos
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_sigForm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (N j : ℕ) (g : Matrix (Fin N) (Fin N) ℂ) (hg : InFlagDomain N j g) :
    ∀ k, k ≤ N → ∃ c : Matrix (Fin N) (Fin N) ℂ, c.BlockTriangular id ∧ IsUnit c.det ∧
      ∀ i m : Fin N, (i : ℕ) < k →
        gramOf (sigForm N j) (g * c) i m = if i = m then ((sigForm N j i : ℝ) : ℂ) else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun a b hab => ?_, by simp, fun i m hi => absurd hi (by omega)⟩
    exact one_apply_ne (show b < a from hab).ne'
  | succ k ih =>
    intro hk
    obtain ⟨c, hc, hcu, hA⟩ := ih (by omega)
    have hhu : IsUnit (g * c).det := by
      rw [det_mul]
      exact hg.1.mul hcu
    have hpiv : 0 < sigForm N j ⟨k, by omega⟩ *
        (gramOf (sigForm N j) (g * c) ⟨k, by omega⟩ ⟨k, by omega⟩).re := by
      by_cases hkn : k < N - j
      · have h1 := pivot_neg (sigForm N j) g c (N - j) hg.2 hc hcu ⟨k, by omega⟩ hkn
        have h2 : sigForm N j ⟨k, by omega⟩ = -1 := by simp [sigForm, hkn]
        rw [h2]
        linarith
      · have h1 := pivot_pos j (g * c) hhu ⟨k, by omega⟩ (not_lt.1 hkn)
          (fun i m hi => hA i m (by omega))
        have h2 : sigForm N j ⟨k, by omega⟩ = 1 := by simp [sigForm, hkn]
        rw [h2]
        linarith
    obtain ⟨E, hE, hEu, hEA⟩ := step (sigForm N j) (sigForm_mul_self N j)
      (gramOf (sigForm N j) (g * c)) (gramOf_isHermitian _ _) ⟨k, by omega⟩
      (fun i m hi => hA i m hi) hpiv
    refine ⟨c * E, hc.mul hE, ?_, ?_⟩
    · rw [det_mul]
      exact hcu.mul hEu
    · intro i m hi
      rw [← Matrix.mul_assoc, gramOf_mul]
      exact hEA i m (Fin.le_def.2 (by simp; omega))
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
