-- Prove2me | solution 1 for V7.Stage4AboveTwoPrimalRepair.primalPotential_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:47:49.698538+00:00
-- url     : https://prove2.me/submissions/416b9812-788a-4d3b-b0bd-a1c7f7d64c63

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_67.hex_d9.Thm_V7_aboveGeometry
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
namespace V7.Stage4AboveTwoPrimalRepair
private lemma aboveMirrorMap_zero {p : ℝ} (d : ℕ) :
    aboveMirrorMap p (0 : Point d) = 0 := by
  unfold aboveMirrorMap O3.powerDualityMap
  funext i
  simp
private lemma weight_pos_on_horizon (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ k ≤ n, 0 < u k := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  by_cases hk0 : k = 0
  · simpa [hk0] using hu0
  by_cases hkn : k < n
  · exact (hweights k hkn).1
  · have hkeq : k = n := by omega
    rw [hkeq, hun]
    exact (hweights (n - 1) (by omega)).1
private lemma increment_succ_nonneg (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ k < n, 0 ≤ dw (k + 1) := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  by_cases hnext : k + 1 < n
  · rw [(hweights (k + 1) hnext).2.2.1]
    rw [if_neg (by omega)]
    exact sub_nonneg.mpr (hweights k hk).2.1
  · have heq : k + 1 = n := by omega
    rw [heq, hdwn]
end V7.Stage4AboveTwoPrimalRepair
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage4AboveTwoPrimalRepair
namespace V7.Stage4AboveTwoPrimalRepair
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d) :
    primalPotential p n data z ≤ aboveH p z := by
  rcases hass with
    ⟨hdyn, hconv, hgrad, hfstar, hmin, hcoeff, hs0, hv0, hx0,
      hstep, htrace, hlen, hqueried⟩
  have hn : 1 ≤ n := hdyn.1
  have hfirst := O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient hconv hgrad
  have hv_all : ∀ k ≤ n, data.v k = aboveMirrorMap p (data.s k) := by
    intro k hk
    cases k with
    | zero => rw [hv0, hs0, aboveMirrorMap_zero]
    | succ k => exact (hstep k (by omega)).2.1
  have hu_nonneg : ∀ k < n, 0 ≤ data.u k := by
    intro k hk
    exact (weight_pos_on_horizon n data.u data.dw data.alpha data.c data.b
      hcoeff k (by omega)).le
  have hdw_succ_nonneg : ∀ k < n, 0 ≤ data.dw (k + 1) :=
    increment_succ_nonneg n data.u data.dw data.alpha data.c data.b hcoeff
  have hconvB : ∀ a b : Point d,
      0 ≤ FunctionBregman data.oracle.value data.oracle.gradient a b := by
    intro a b
    unfold FunctionBregman
    have h := hfirst b a
    linarith
  have hguard : ∀ k < n,
      0 ≤ FunctionBregman data.oracle.value data.oracle.gradient
          (data.x k) (data.x (k + 1)) -
        (1 / 2) *
          (lpNorm (conjugateExponent p)
            (data.oracle.gradient (data.x k) -
              data.oracle.gradient (data.x (k + 1)))) ^ (2 : ℕ) := by
    intro k hk
    exact sub_nonneg.mpr (hstep k hk).2.2.2
  have hmirror : ∀ k < n,
      0 ≤ FunctionBregman (aboveHstar p) (aboveMirrorMap p)
          (data.s k) (data.s (k + 1)) -
        aboveUniformConstant p *
          (lpNorm p (data.v (k + 1) - data.v k)) ^ p := by
    intro k hk
    have hconj := (V7.aboveGeometry p hp d).2.2.2
      (data.s k) (data.s (k + 1))
    have huni := (V7.aboveGeometry p hp d).2.2.1
      (aboveMirrorMap p (data.s (k + 1))) (aboveMirrorMap p (data.s k))
    rw [hconj]
    rw [← hv_all (k + 1) (by omega), ← hv_all k (by omega)] at huni ⊢
    exact sub_nonneg.mpr (by simpa [aboveUniformConstant] using huni)
  unfold primalPotential
  have h0 : 0 ≤ data.u 0 *
      FunctionBregman data.oracle.value data.oracle.gradient z (data.x 0) :=
    mul_nonneg (weight_pos_on_horizon n data.u data.dw data.alpha data.c data.b
      hcoeff 0 (by omega)).le (hconvB z (data.x 0))
  have hsumZ : 0 ≤ ∑ k ∈ Finset.range n,
      data.dw (k + 1) * FunctionBregman data.oracle.value data.oracle.gradient
        z (data.x (k + 1)) := by
    exact Finset.sum_nonneg fun k hk =>
      mul_nonneg (hdw_succ_nonneg k (Finset.mem_range.mp hk)) (hconvB _ _)
  have hsumG : 0 ≤ ∑ k ∈ Finset.range n,
      data.u k *
        (FunctionBregman data.oracle.value data.oracle.gradient
            (data.x k) (data.x (k + 1)) -
          (1 / 2) *
            (lpNorm (conjugateExponent p)
              (data.oracle.gradient (data.x k) -
                data.oracle.gradient (data.x (k + 1)))) ^ (2 : ℕ)) := by
    exact Finset.sum_nonneg fun k hk =>
      mul_nonneg (hu_nonneg k (Finset.mem_range.mp hk))
        (hguard k (Finset.mem_range.mp hk))
  have hsumH : 0 ≤ ∑ k ∈ Finset.range n,
      (FunctionBregman (aboveHstar p) (aboveMirrorMap p)
          (data.s k) (data.s (k + 1)) -
        aboveUniformConstant p *
          (lpNorm p (data.v (k + 1) - data.v k)) ^ p) := by
    exact Finset.sum_nonneg fun k hk => hmirror k (Finset.mem_range.mp hk)
  linarith [add_nonneg (add_nonneg (add_nonneg h0 hsumZ) hsumG) hsumH]
end V7.Stage4AboveTwoPrimalRepair
