-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ShareBound_proof_fb15a6394178
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:43:24.717499+00:00
-- url     : https://prove2.me/submissions/3505a765-5994-4629-b6f6-d9330547b482

import Mathlib
import Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Definitions.hex_d4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShare
import Theorems.hex_96.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_inv_ee19d30ac963
import Theorems.hex_67.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_le_sixteen_mul_shareExp_8a77a979aa2c
import Theorems.hex_82.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_share_pointwise_03d753e4bd0e
import Theorems.hex_31.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3
import Theorems.hex_be.hex_99.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_pow_4669350e8482
import Theorems.hex_07.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ShareCore_proof_32aa168c3e21
import Theorems.hex_1d.hex_08.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ShareNumbers_proof_d49dcebd539f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace ShareBound
theorem _root_.solution (hNorm : NormLemma.Statement) : ShareBound.Statement := by
  intro n MS _ _ _ _ De z δ e f τ w₀ s hF hθ hτ hW wn rh κ Cf Cτ cw CompactFixesLatticeTheory K hDe hcov hf hτ hw₀
    hw₀0 hs hF0 hθ0 hτ0 hW0 hκ hbk hfb hex hτne htau hcw hwn hw hK hfl
  obtain ⟨θ, Cθ, hθ, hθne, hθb⟩ := hex
  set a := shareExp e

  set θ' : MS → ℂ := fun p => θ p * (w₀ p ^ e)⁻¹
  have hw₀e : HolomorphicAlong z (fun p => w₀ p ^ e) := hw₀.pow e
  have hθ' : HolomorphicAlong z θ' := hθ.mul (hw₀e.inv fun p => pow_ne_zero _ (hw₀0 p))
  have hθ'ne : θ' ≠ 0 := by
    intro H
    apply hθne
    funext p
    have := congrFun H p
    simp only [θ', Pi.zero_apply, mul_eq_zero, inv_eq_zero] at this
    exact this.resolve_right (pow_ne_zero _ (hw₀0 p))
  have hbound : ∀ p, ‖f p * θ' p * τ p ^ a‖ ≤
      Cf * Cθ * Cτ ^ a * Real.exp (K * (4 * a - e / 4)) * (CompactFixesLatticeTheory / Real.sqrt cw) ^ e / κ *
        (1 + normSq (z p)) ^ ((e : ℝ) / 2) := by
    intro p
    have hsum : ‖w₀ p‖ ^ 2 + ∑ i, ‖s i p‖ ^ 2 = ‖w₀ p‖ ^ 2 * (1 + normSq (z p)) := by
      simp only [hs p, norm_mul, mul_pow, normSq, ← Finset.sum_mul]
      ring
    have hfl' : wn p ≤ CompactFixesLatticeTheory * (hW p * (‖w₀ p‖ * Real.sqrt (1 + normSq (z p)))) := by
      have := hfl p
      rwa [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have hN : 0 ≤ normSq (z p) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have := share_pointwise (le_sixteen_mul_shareExp e) (norm_nonneg (f p)) (norm_nonneg (θ p))
      (norm_nonneg (τ p)) (norm_pos_iff.2 (hw₀0 p)) hN (hF0 p) (hθ0 p) (hτ0 p) (hW0 p) hκ
      (hbk p) (hfb p) (hθb p) (htau p) hcw (hwn p) (hw p) (hK p) hfl'
    simpa only [θ', norm_mul, norm_inv, norm_pow] using this
  by_cases H : ∀ p, z p = 0 → OrderGT z f p e
  · left
    exact ShareCore.proof hNorm n MS De z δ f θ' τ _ e a hDe hcov hf hθ' hτ hθ'ne hτne hbound H
  · right
    push Not at H
    exact H
end ShareBound
end GroundTheory.Heights₂.Heights.EffectiveHS
