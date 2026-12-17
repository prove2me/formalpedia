-- Prove2me | solution 2 for GlobalTheory.ClosureRR.eventually_le_of_abs_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:10:14.218294+00:00
-- url     : https://prove2.me/submissions/1ffa82bc-c9f8-45a4-bd31-5482e60cbafa

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_70.hex_44.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_NefRiemannRochAsymptotic
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_3f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H0LowerBoundIntersectionNumberClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ClosureRR
theorem _root_.solution (k C : ℕ) (T : ℤ) (q : ℚ) (hq : q < T) (h : ℕ → ℕ)
    (hC : ∀ m : ℕ, |(k.factorial : ℤ) * (h m : ℤ) - T * (m : ℤ) ^ k| ≤
      C * ((k : ℤ) * ((m : ℤ) + 1) ^ (k - 1))) :
    ∃ l₁ : ℕ, ∀ l, l₁ ≤ l → q * (l : ℚ) ^ k / k.factorial ≤ (h l : ℚ) := by
  have hd : (0:ℚ) < (T:ℚ) - q := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℚ, M = (C:ℚ) * (k:ℚ) * 2 ^ (k - 1) := ⟨_, rfl⟩
  refine ⟨max 1 ⌈M / ((T:ℚ) - q)⌉₊, fun l hl => ?_⟩
  have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hl2 : M / ((T:ℚ) - q) ≤ (l:ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hl)
  have hdl : M ≤ ((T:ℚ) - q) * l := by
    rw [div_le_iff₀ hd] at hl2; linarith
  have key : (C:ℚ) * ((k:ℚ) * ((l:ℚ) + 1) ^ (k - 1)) ≤ ((T:ℚ) - q) * (l:ℚ) ^ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0; simp; linarith
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hM ⊢
      have hl1' : (1:ℚ) ≤ l := by exact_mod_cast hl1
      have h1 : ((l:ℚ) + 1) ^ j ≤ 2 ^ j * (l:ℚ) ^ j := by
        rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); linarith
      have hC0 : (0:ℚ) ≤ (C:ℚ) * ((j + 1 : ℕ) : ℚ) := by positivity
      calc (C:ℚ) * (((j + 1 : ℕ) : ℚ) * ((l:ℚ) + 1) ^ j)
          = (C:ℚ) * ((j + 1 : ℕ) : ℚ) * ((l:ℚ) + 1) ^ j := by ring
        _ ≤ (C:ℚ) * ((j + 1 : ℕ) : ℚ) * (2 ^ j * (l:ℚ) ^ j) := mul_le_mul_of_nonneg_left h1 hC0
        _ = M * (l:ℚ) ^ j := by rw [hM]; ring
        _ ≤ ((T:ℚ) - q) * l * (l:ℚ) ^ j := mul_le_mul_of_nonneg_right hdl (by positivity)
        _ = ((T:ℚ) - q) * (l:ℚ) ^ (j + 1) := by ring
  have hc := (abs_le.mp (hC l)).1
  have hc' : (-((C:ℚ) * ((k:ℚ) * ((l:ℚ) + 1) ^ (k - 1))) : ℚ) ≤ (k.factorial : ℚ) * (h l : ℚ) - (T:ℚ) * (l:ℚ) ^ k := by
    have := (show (((-((C:ℤ) * ((k : ℤ) * ((l : ℤ) + 1) ^ (k - 1)))) : ℤ) : ℚ) ≤ ((((k.factorial : ℤ) * (h l : ℤ) - T * (l : ℤ) ^ k) : ℤ) : ℚ) by exact_mod_cast hc)
    push_cast at this; linarith
  have hf : (0:ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf]
  nlinarith [key, hc']
