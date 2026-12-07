-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.tsum_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:23.743031+00:00
-- url     : https://prove2.me/submissions/65d75b0d-4a48-417a-be11-40948c020efe

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_ff.hex_ce.Thm_GlobalTheory_CompanionTheory_RSEuler_summable_cst
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution (g : ℕ → ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hg0 : g 0 ≤ 1)
    (hg : ∀ n, 0 ≤ g n) (hb : ∀ n, g n ≤ ((n : ℝ) + 1) ^ 2 * x ^ n) :
    Summable g ∧ ∑' n, g n ≤ 1 + cst * x := by
  have hle : ∀ n, g (n + 1) ≤ x * (((n : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ n) := fun n => by
    refine (hb (n + 1)).trans ?_
    have : x ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hx0 hx n
    push_cast
    calc ((n : ℝ) + 1 + 1) ^ 2 * x ^ (n + 1) = x * (((n : ℝ) + 2) ^ 2 * x ^ n) := by ring
      _ ≤ _ := by gcongr
  have hs1 : Summable fun n => g (n + 1) :=
    Summable.of_nonneg_of_le (fun n => hg _) hle (summable_cst.mul_left x)
  have hs : Summable g := (summable_nat_add_iff 1).1 hs1
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add]
  have := hs1.tsum_le_tsum hle (summable_cst.mul_left x)
  rw [tsum_mul_left] at this
  have e : x * ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ n = cst * x := by rw [cst]; ring
  linarith
end GlobalTheory.CompanionTheory.RSEuler
