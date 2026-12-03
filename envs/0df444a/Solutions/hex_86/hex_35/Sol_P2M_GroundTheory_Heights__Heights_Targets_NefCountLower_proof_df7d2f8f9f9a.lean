-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NefCountLower_proof_df7d2f8f9f9a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:51:01.469954+00:00
-- url     : https://prove2.me/submissions/9b60b616-baad-486a-a2a6-52e5eecb1ba7

import Mathlib
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_50.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallSectionEventually
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
import Definitions.hex_82.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountLower
import Theorems.hex_ec.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Targets_smallSectionCount_le_shift_23dd0953578b
import Theorems.hex_b7.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Targets_eventually_mul_pow_le_shift_c29f042c10a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace NefCountLower
theorem _root_.solution (hM : NefCountAlongMultiples.Statement) (hS : NefSmallSectionEventually.Statement)
    (hPk : PackingStatement) : NefCountLower.Statement := by
  intro K _ ι _ Ω _ y D A P0 II hII har hb hP0 hs hc hnef hgen hht ε hε
  set T := II K ι (mCoordIdeal y) (D + 1) (fun _ => A)
  have hfac : (0 : ℝ) < ((D + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  by_cases hT : T - ε ≤ 0
  · exact Eventually.of_forall fun n =>
      (mul_nonpos_of_nonpos_of_nonneg hT (by positivity)).trans (Real.log_natCast_nonneg _)
  rw [not_le] at hT
  obtain ⟨a, ha, hak⟩ := hM K ι Ω y D A P0 II hII har hb hP0 hs hc hnef hgen hht (ε / 2) (by linarith)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hak
  obtain ⟨n₀, hn₀⟩ :=
    eventually_atTop.1 (hS K ι Ω y D A P0 II hII har hb hP0 hs hc hnef hgen hht (by linarith))
  have hfin := (hPk K ι Ω y D A (chartLat y A.a) har hb hs.1
    (fun τ _ hs' c hc' => isIntegral_algebraMap (x := (⟨_, hs' c hc'⟩ : chartRingZ y c)))).1
  filter_upwards [eventually_mul_pow_le_shift D (n₀ + a) (b := T - ε) (c := T - ε / 2) (by linarith)
    (by linarith), eventually_ge_atTop (n₀ + a + a * k₀)] with n hn hge
  obtain ⟨k, r, hr, hnk⟩ : ∃ k r, r < a ∧ n = a * k + (n₀ + r) :=
    ⟨(n - n₀) / a, (n - n₀) % a, Nat.mod_lt _ ha, by have := Nat.div_add_mod (n - n₀) a; omega⟩
  have hkk : k₀ ≤ k := by
    by_contra hlt
    have : a * k + a ≤ a * k₀ := by nlinarith
    omega
  obtain ⟨t, ht, ht0, hts⟩ := hn₀ (n₀ + r) (by omega)
  have hL : (n : ℝ) - ((n₀ + a : ℕ) : ℝ) ≤ ((a * k : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ ((a * k : ℕ) : ℝ) + ((n₀ + a : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ a * k + (n₀ + a))
    linarith
  have hL0 : (0 : ℝ) ≤ (n : ℝ) - ((n₀ + a : ℕ) : ℝ) := by
    have : ((n₀ + a : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n₀ + a ≤ n)
    linarith
  have hpow := pow_le_pow_left₀ hL0 hL (D + 1)
  calc (T - ε) * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ))
      = ((T - ε) * (n : ℝ) ^ (D + 1)) / ((D + 1).factorial : ℝ) := by ring
    _ ≤ ((T - ε / 2) * ((n : ℝ) - ((n₀ + a : ℕ) : ℝ)) ^ (D + 1)) / ((D + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hn hfac.le
    _ ≤ ((T - ε / 2) * ((a * k : ℕ) : ℝ) ^ (D + 1)) / ((D + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) hfac.le
    _ = (T - ε / 2) * (((a * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by ring
    _ ≤ smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) (a * k) := hk₀ k hkk
    _ ≤ smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) (a * k + (n₀ + r)) :=
        smallSectionCount_le_shift ht ht0 hts (hfin _)
    _ = smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) n := by rw [← hnk]
end NefCountLower
end GroundTheory.Heights₂.Heights.Targets
