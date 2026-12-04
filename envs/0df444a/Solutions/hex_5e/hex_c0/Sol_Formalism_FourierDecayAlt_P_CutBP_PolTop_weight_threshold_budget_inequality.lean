-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.PolTop.weight_threshold_budget_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:46:42.738265+00:00
-- url     : https://prove2.me/submissions/0922e1ea-e341-43b3-8424-cedad93855c1

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.PolTop
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP.PolTop
theorem _root_.solution (c₃ Cb A : ℝ) (r k N L o κ : ℕ) (hL : L ≤ N)
    (ho : (o : ℝ) ≤ Cb * (L : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ)) (hκ : (κ : ℝ) ≤ Cb * ((r : ℝ) + 1) * (o : ℝ))
    (hA : (|c₃| + 5 * max Cb 0 + max Cb 0 ^ 2) * ((r : ℝ) + 1) ^ 4 *
      ((N : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A) :
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤
      A - 2 * ((r : ℝ) + 1) * o - ((κ : ℝ) + 3 * ((r : ℝ) + 1) * o) := by
  have hn : ((2 * r + k + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + k + 1 := by push_cast; ring
  rw [hn] at ho ⊢
  set s : ℝ := (r : ℝ) + 1 with hs
  set n : ℝ := 2 * (r : ℝ) + k + 1 with hn'
  set D : ℝ := max Cb 0 with hD
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hn1 : 1 ≤ n := by rw [hn']; linarith
  have hrn : (r : ℝ) ≤ n - 1 := by rw [hn']; linarith
  have hD0 : 0 ≤ D := le_max_right _ _
  have hCbD : Cb ≤ D := le_max_left _ _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLN : (L : ℝ) ≤ N := by exact_mod_cast hL
  have ho0 : (0 : ℝ) ≤ o := Nat.cast_nonneg o
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hn0 : 0 ≤ n := by linarith
  have hs0 : 0 ≤ s := by linarith
  have ho' : (o : ℝ) ≤ D * N * n := by
    calc (o : ℝ) ≤ Cb * L * n := ho
      _ ≤ D * L * n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbD hL0) hn0
      _ ≤ D * N * n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLN hD0) hn0
  have hκ' : (κ : ℝ) ≤ D * D * s * N * n := by
    calc (κ : ℝ) ≤ Cb * s * o := hκ
      _ ≤ D * s * o := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbD hs0) ho0
      _ ≤ D * s * (D * N * n) := mul_le_mul_of_nonneg_left ho' (mul_nonneg hD0 hs0)
      _ = D * D * s * N * n := by ring
  have hs4 : s ≤ s ^ 4 := le_self_pow₀ hs1 (by norm_num)
  have hs24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
  have hnn : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hrn1 : (r : ℝ) * n + 1 ≤ n ^ 3 := by
    have h1 : (r : ℝ) * n ≤ (n - 1) * n := mul_le_mul_of_nonneg_right hrn hn0
    have h2 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith
  have hT1 : 0 ≤ s ^ 4 * (N * n ^ 2) := by positivity
  have hT2 : 0 ≤ s ^ 4 * n ^ 3 := by positivity
  have hc3 : c₃ * s ^ 2 * ((r : ℝ) * n + 1) ≤ |c₃| * (s ^ 4 * n ^ 3) := by
    have h0 : 0 ≤ s ^ 2 * ((r : ℝ) * n + 1) := by positivity
    calc c₃ * s ^ 2 * ((r : ℝ) * n + 1) = c₃ * (s ^ 2 * ((r : ℝ) * n + 1)) := by ring
      _ ≤ |c₃| * (s ^ 2 * ((r : ℝ) * n + 1)) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |c₃| * (s ^ 4 * n ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul hs24 hrn1 (by positivity) (by positivity)) (abs_nonneg _)
  have hsn : s * N * n ≤ s ^ 4 * (N * n ^ 2) := by
    have := mul_le_mul hs4 (mul_le_mul_of_nonneg_left hnn hN0) (by positivity) (by positivity)
    linarith
  have hA' : |c₃| * (s ^ 4 * n ^ 3) + 5 * D * (s ^ 4 * (N * n ^ 2)) + D ^ 2 * (s ^ 4 * (N * n ^ 2)) ≤ A := by
    have hmain : |c₃| * (s ^ 4 * n ^ 3) + 5 * D * (s ^ 4 * (N * n ^ 2)) + D ^ 2 * (s ^ 4 * (N * n ^ 2)) ≤
        (|c₃| + 5 * D + D ^ 2) * s ^ 4 * (N * n ^ 2 + n ^ 3) := by
      have h1 : 0 ≤ 5 * D * (s ^ 4 * n ^ 3) := by positivity
      have h2 : 0 ≤ D ^ 2 * (s ^ 4 * n ^ 3) := by positivity
      have h3 : 0 ≤ |c₃| * (s ^ 4 * (N * n ^ 2)) := by positivity
      linarith
    linarith
  have h5 : 5 * s * o ≤ 5 * D * (s ^ 4 * (N * n ^ 2)) := by
    have : s * o ≤ s * (D * N * n) := mul_le_mul_of_nonneg_left ho' hs0
    have : D * (s * N * n) ≤ D * (s ^ 4 * (N * n ^ 2)) := mul_le_mul_of_nonneg_left hsn hD0
    linarith
  have h6 : D * D * s * N * n ≤ D ^ 2 * (s ^ 4 * (N * n ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hsn (mul_nonneg hD0 hD0)
    linarith
  linarith
end Formalism.FourierDecayAlt.P.CutBP.PolTop
