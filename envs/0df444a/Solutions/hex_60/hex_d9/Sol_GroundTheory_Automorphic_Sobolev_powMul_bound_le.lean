-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.powMul_bound_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:54.898214+00:00
-- url     : https://prove2.me/submissions/8009c0eb-3065-4280-a211-e0a69164248a

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {B L : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) {p q i : ℕ} (hp : 1 ≤ p)
    (hq : q + 1 ≤ p) (hqi : q + i ≤ p) :
    (p : ℝ) ^ i * (B * L ^ q * (q : ℝ) ^ q) ≤ B * L ^ (p - 1) * (p : ℝ) ^ p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (q : ℝ) ^ q ≤ (p : ℝ) ^ q :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : q ≤ p)) _
  have h2 : (p : ℝ) ^ i * (p : ℝ) ^ q ≤ (p : ℝ) ^ p := by
    rw [← pow_add]; exact pow_le_pow_right₀ hp' (by omega)
  have h3 : L ^ q ≤ L ^ (p - 1) := pow_le_pow_right₀ hL (by omega)
  have hpi : 0 ≤ (p : ℝ) ^ i := by positivity
  have hqq : 0 ≤ (q : ℝ) ^ q := by positivity
  calc (p : ℝ) ^ i * (B * L ^ q * (q : ℝ) ^ q) = B * L ^ q * ((p : ℝ) ^ i * (q : ℝ) ^ q) := by ring
    _ ≤ B * L ^ (p - 1) * ((p : ℝ) ^ i * (p : ℝ) ^ q) := by gcongr
    _ ≤ B * L ^ (p - 1) * (p : ℝ) ^ p := by gcongr
end GroundTheory.Automorphic.Sobolev
