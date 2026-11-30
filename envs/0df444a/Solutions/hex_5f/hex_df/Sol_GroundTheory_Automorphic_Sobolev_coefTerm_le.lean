-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.coefTerm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:50.727595+00:00
-- url     : https://prove2.me/submissions/03d4dc7b-058b-47b2-ac53-6151b5295da4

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
theorem _root_.solution {B L Ma : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) (hMa : 0 ≤ Ma) {p k i q : ℕ}
    (hp : 1 ≤ p) (hk : k ≤ p) (hqi : q + i ≤ p) :
    (k.choose i : ℝ) * (Ma ^ i * i.factorial) * (B * L ^ q * (q : ℝ) ^ q) ≤
      B * L ^ p * (p : ℝ) ^ p * (Ma / L) ^ i := by
  have hL0 : 0 < L := by linarith
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hc : (k.choose i : ℝ) * i.factorial ≤ (p : ℝ) ^ i := by
    have : k.choose i * i.factorial ≤ p ^ i := by
      calc k.choose i * i.factorial = k.descFactorial i := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
        _ ≤ k ^ i := Nat.descFactorial_le_pow _ _
        _ ≤ p ^ i := Nat.pow_le_pow_left hk _
    exact_mod_cast this
  have hiq : i ≤ p := by omega
  have h1 : (q : ℝ) ^ q ≤ (p : ℝ) ^ q :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : q ≤ p)) _
  have h2 : (p : ℝ) ^ i * (p : ℝ) ^ q ≤ (p : ℝ) ^ p := by
    rw [← pow_add]; exact pow_le_pow_right₀ hp' (by omega)
  have h3 : L ^ q ≤ L ^ (p - i) := pow_le_pow_right₀ hL (by omega)
  have hLp : L ^ p = L ^ (p - i) * L ^ i := by rw [← pow_add, Nat.sub_add_cancel hiq]
  have hLi : 0 < L ^ i := by positivity
  rw [div_pow, hLp]
  have hqq : 0 ≤ (q : ℝ) ^ q := by positivity
  have hMi : 0 ≤ Ma ^ i := by positivity
  have hfac : 0 ≤ (i.factorial : ℝ) := by positivity
  have hch : 0 ≤ (k.choose i : ℝ) := by positivity
  calc (k.choose i : ℝ) * (Ma ^ i * i.factorial) * (B * L ^ q * (q : ℝ) ^ q)
      = Ma ^ i * B * L ^ q * (((k.choose i : ℝ) * i.factorial) * (q : ℝ) ^ q) := by ring
    _ ≤ Ma ^ i * B * L ^ (p - i) * ((p : ℝ) ^ i * (p : ℝ) ^ q) := by gcongr
    _ ≤ Ma ^ i * B * L ^ (p - i) * (p : ℝ) ^ p := by gcongr
    _ = B * (L ^ (p - i) * L ^ i) * (p : ℝ) ^ p * (Ma ^ i / L ^ i) := by
        field_simp
end GroundTheory.Automorphic.Sobolev
