-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.not_order_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:58.979133+00:00
-- url     : https://prove2.me/submissions/02196c9c-9217-41d8-b930-fcc47f57c5fb

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution {h : ℂ → ℂ} {z : ℂ} (n : ℕ) (c : ℕ → ℂ → ℂ) (hc : ∀ i, ContinuousAt (c i) z)
    (hrel : ∀ᶠ w in 𝓝[≠] z, h w ^ n + ∑ i ∈ Finset.range n, c i w * h w ^ i = 0) :
    ¬ meromorphicOrderAt h z < 0 := by
  intro hneg
  have hinf := tendsto_cobounded_of_meromorphicOrderAt_neg hneg
  have hinv : Tendsto (fun w => (h w)⁻¹) (𝓝[≠] z) (𝓝 0) := tendsto_inv₀_cobounded.comp hinf
  have hne : ∀ᶠ w in 𝓝[≠] z, h w ≠ 0 := by
    have : ({0}ᶜ : Set ℂ) ∈ Bornology.cobounded ℂ := Bornology.isBounded_def.1 Bornology.isBounded_singleton
    exact hinf this
  have hF : Tendsto (fun w => 1 + ∑ i ∈ Finset.range n, c i w * ((h w)⁻¹) ^ (n - i)) (𝓝[≠] z)
      (𝓝 (1 + ∑ i ∈ Finset.range n, c i z * (0 : ℂ) ^ (n - i))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      ((hc i).tendsto.mono_left nhdsWithin_le_nhds).mul (hinv.pow _))
  have hlim : (1 + ∑ i ∈ Finset.range n, c i z * (0 : ℂ) ^ (n - i)) = 1 := by
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : n - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    rw [zero_pow this, mul_zero]
  have hev : ∀ᶠ w in 𝓝[≠] z, (1 + ∑ i ∈ Finset.range n, c i w * ((h w)⁻¹) ^ (n - i)) = 0 := by
    filter_upwards [hrel, hne] with w hw hw0
    have hp : h w ^ n ≠ 0 := pow_ne_zero _ hw0
    have e : (1 + ∑ i ∈ Finset.range n, c i w * ((h w)⁻¹) ^ (n - i)) * h w ^ n =
        h w ^ n + ∑ i ∈ Finset.range n, c i w * h w ^ i := by
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := (Finset.mem_range.1 hi).le
      have e2 : h w ^ n = h w ^ (n - i) * h w ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [e2, inv_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hw0)]
    rw [hw] at e
    exact (mul_eq_zero.1 e).resolve_right hp
  have h1 := tendsto_nhds_unique hF (tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm))
  rw [hlim] at h1
  exact one_ne_zero h1
end GlobalTheory.KZ.LevelOneFrac
