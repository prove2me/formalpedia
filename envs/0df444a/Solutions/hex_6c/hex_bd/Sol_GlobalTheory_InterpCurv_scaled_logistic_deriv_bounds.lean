-- Prove2me | solution 1 for GlobalTheory.InterpCurv.scaled_logistic_deriv_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:21.586156+00:00
-- url     : https://prove2.me/submissions/31288435-36fe-4d39-8b68-bea9a65de418

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution :
    ∀ (κ t σ ρ : ℝ), 0 < κ → 0 ≤ t → t ≤ 1 → 0 < σ → σ < 1 → 0 ≤ ρ → |t * (-κ * σ * (1 - σ))| + |t * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ))| ≤ (κ + κ ^ 2) * (1 - t * σ) ∧ |t * (-κ * σ * (1 - σ))| + |t * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ))| ≤ (κ + κ ^ 2) * (t * σ + ρ * (1 - t * σ)) ∧ (t * (-κ * σ * (1 - σ))) ^ 2 ≤ (κ + κ ^ 2) * (t * σ) * (t * σ + ρ * (1 - t * σ)) := by
  intro κ t σ ρ hκ ht0 ht1 hσ0 hσ1 hρ
  have h1σ : 0 ≤ 1 - σ := by linarith
  have hb : 0 ≤ t * σ := mul_nonneg ht0 hσ0.le
  have hbσ : t * σ ≤ σ := by nlinarith
  have hb1 : 0 ≤ 1 - t * σ := by linarith
  have ha : 0 ≤ t * σ * (1 - σ) := mul_nonneg hb h1σ
  have hk2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have hK : 0 ≤ κ + κ ^ 2 := by linarith
  have e1 : |t * (-κ * σ * (1 - σ))| = κ * (t * σ * (1 - σ)) := by
    have : t * (-κ * σ * (1 - σ)) = -(κ * (t * σ * (1 - σ))) := by ring
    rw [this, abs_neg, abs_of_nonneg (mul_nonneg hκ.le ha)]
  have e2 : |t * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ))| ≤ κ ^ 2 * (t * σ * (1 - σ)) := by
    have : t * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ)) = (κ ^ 2 * (t * σ * (1 - σ))) * (1 - 2 * σ) := by
      ring
    rw [this, abs_mul, abs_of_nonneg (mul_nonneg hk2 ha)]
    have h : |1 - 2 * σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_of_le_one_right (mul_nonneg hk2 ha) h
  have hsum : |t * (-κ * σ * (1 - σ))| + |t * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ))|
      ≤ (κ + κ ^ 2) * (t * σ * (1 - σ)) := by
    rw [e1]; nlinarith
  have hab : t * σ * (1 - σ) ≤ t * σ := mul_le_of_le_one_right hb (by linarith)
  have ha1 : t * σ * (1 - σ) ≤ 1 - t * σ := by
    have h1 : t * σ * (1 - σ) ≤ 1 - σ := mul_le_of_le_one_left h1σ (by linarith)
    linarith
  have hρb : 0 ≤ ρ * (1 - t * σ) := mul_nonneg hρ hb1
  refine ⟨hsum.trans (mul_le_mul_of_nonneg_left ha1 hK),
    hsum.trans (mul_le_mul_of_nonneg_left (by linarith) hK), ?_⟩
  have e3 : (t * (-κ * σ * (1 - σ))) ^ 2 = κ ^ 2 * ((t * σ * (1 - σ)) * (t * σ * (1 - σ))) := by
    ring
  have h4 : (t * σ * (1 - σ)) * (t * σ * (1 - σ)) ≤ (t * σ) * (t * σ + ρ * (1 - t * σ)) :=
    mul_le_mul hab (by linarith) ha hb
  rw [e3, mul_assoc (κ + κ ^ 2)]
  exact mul_le_mul (by linarith) h4 (mul_nonneg ha ha) hK
end GlobalTheory.InterpCurv
