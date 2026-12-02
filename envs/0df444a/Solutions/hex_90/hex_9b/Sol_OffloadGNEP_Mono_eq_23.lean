-- Prove2me | solution 1 for OffloadGNEP.Mono.eq_23
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:50.427636+00:00
-- url     : https://prove2.me/submissions/c08a3da2-cbdc-4db6-bed5-0c63e1577f5b

import Mathlib
import Definitions.hex_ab.hex_e8.Def_OffloadGNEP_Mono_Setting

set_option autoImplicit false

open OffloadGNEP.Mono

theorem solution {N : ℕ} (P : Params N) (hA : P.AssumptionA) (hS : P.Standing)
    (x : Fin N → Tier → ℝ) (hx : x ∈ K P) :
    1 / ((P.n : ℝ) * D P x) * (Real.sqrt N * eucNorm (xdelta P x) - ∑ u, xdelta P x u) ≤
        1 / ((P.n : ℝ) * D P x) * (deltaMax P * P.chi * Real.sqrt N * (Real.sqrt N - 1)) ∧
      1 / ((P.n : ℝ) * D P x) * (deltaMax P * P.chi * Real.sqrt N * (Real.sqrt N - 1)) ≤
        deltaMax P / (1 - P.Umax) * ((N : ℝ) * P.chi / P.n) := by
  classical
  cases N with
  | zero => simp [eucNorm]
  | succ k =>
    have hn : 0 < (P.n : ℝ) := by exact_mod_cast hS.1
    have hu : 0 < 1 - P.Umax := sub_pos.mpr hA.2.1
    have hDlower : 1 - P.Umax ≤ D P x := by
      have hload : load P x ≤ P.Umax := hx.2
      unfold D
      linarith
    have hDpos : 0 < D P x := lt_of_lt_of_le hu hDlower
    have hweight : 0 ≤ 1 / ((P.n : ℝ) * D P x) :=
      div_nonneg (by norm_num) (mul_nonneg hn.le hDpos.le)
    have hdelta (u : Fin (k + 1)) : P.delta u ≤ deltaMax P := by
      exact le_ciSup (Set.finite_range P.delta).bddAbove u
    have hmax : 0 ≤ deltaMax P :=
      (le_of_lt (hA.2.2 (0 : Fin (k + 1))).2.2.1).trans (hdelta 0)
    have hchi : 0 ≤ P.chi := hS.2.1.le
    have hcap : 0 ≤ deltaMax P * P.chi := mul_nonneg hmax hchi
    have hvnon (u : Fin (k + 1)) : 0 ≤ xdelta P x u :=
      mul_nonneg (hA.2.2 u).2.2.1.le ((hx.1 u).1 .clet)
    have hvle (u : Fin (k + 1)) : xdelta P x u ≤ deltaMax P * P.chi := by
      have hxc : 0 ≤ x u .clet := (hx.1 u).1 .clet
      have hxcl : 0 ≤ x u .cloud := (hx.1 u).1 .cloud
      have hxcchi : x u .clet ≤ P.chi := by
        have hs : x u .clet + x u .cloud ≤ P.chi := (hx.1 u).2.2.1
        linarith
      change P.delta u * x u .clet ≤ _
      exact (mul_le_mul_of_nonneg_right (hdelta u) hxc).trans
        (mul_le_mul_of_nonneg_left hxcchi hmax)
    have hsum : 0 ≤ ∑ u, xdelta P x u := Finset.sum_nonneg fun u _ => hvnon u
    have hL1 : eucNorm (xdelta P x) ≤ ∑ u, xdelta P x u := by
      apply (Real.sqrt_le_left hsum).mpr
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun u _ => hvnon u
    have hN : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsqrt : 0 ≤ Real.sqrt (k + 1 : ℕ) := Real.sqrt_nonneg _
    have hsqrt1 : 1 ≤ Real.sqrt (k + 1 : ℕ) := by
      apply Real.one_le_sqrt.mpr
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hsqrtSq : (Real.sqrt (k + 1 : ℕ)) ^ 2 = (k + 1 : ℕ) := Real.sq_sqrt hN
    have hLinf : eucNorm (xdelta P x) ≤ deltaMax P * P.chi * Real.sqrt (k + 1 : ℕ) := by
      apply (Real.sqrt_le_left (mul_nonneg hcap hsqrt)).mpr
      calc
        (∑ u, (xdelta P x u) ^ 2) ≤ ∑ _u : Fin (k + 1), (deltaMax P * P.chi) ^ 2 := by
          exact Finset.sum_le_sum fun u _ => by
            simpa only [pow_two] using mul_self_le_mul_self (hvnon u) (hvle u)
        _ = (deltaMax P * P.chi * Real.sqrt (k + 1 : ℕ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, hsqrtSq]
          ring
    have hnorm : Real.sqrt (k + 1 : ℕ) * eucNorm (xdelta P x) - ∑ u, xdelta P x u ≤
        deltaMax P * P.chi * Real.sqrt (k + 1 : ℕ) * (Real.sqrt (k + 1 : ℕ) - 1) := by
      calc
        _ ≤ (Real.sqrt (k + 1 : ℕ) - 1) * eucNorm (xdelta P x) := by linarith
        _ ≤ (Real.sqrt (k + 1 : ℕ) - 1) *
            (deltaMax P * P.chi * Real.sqrt (k + 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left hLinf (sub_nonneg.mpr hsqrt1)
        _ = _ := by ring
    constructor
    · exact mul_le_mul_of_nonneg_left hnorm hweight
    · have hsmall : Real.sqrt (k + 1 : ℕ) * (Real.sqrt (k + 1 : ℕ) - 1) ≤
          ((k + 1 : ℕ) : ℝ) := by nlinarith
      have hnum : deltaMax P * P.chi * Real.sqrt (k + 1 : ℕ) * (Real.sqrt (k + 1 : ℕ) - 1) ≤
          (deltaMax P * P.chi) * (k + 1 : ℕ) := by
        calc
          _ = (deltaMax P * P.chi) *
              (Real.sqrt (k + 1 : ℕ) * (Real.sqrt (k + 1 : ℕ) - 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hcap
      have hrecip : 1 / ((P.n : ℝ) * D P x) ≤ 1 / ((P.n : ℝ) * (1 - P.Umax)) := by
        exact one_div_le_one_div_of_le (mul_pos hn hu)
          (mul_le_mul_of_nonneg_left hDlower hn.le)
      calc
        _ ≤ 1 / ((P.n : ℝ) * D P x) * ((deltaMax P * P.chi) * (k + 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left hnum hweight
        _ ≤ 1 / ((P.n : ℝ) * (1 - P.Umax)) * ((deltaMax P * P.chi) * (k + 1 : ℕ)) :=
          mul_le_mul_of_nonneg_right hrecip (mul_nonneg hcap hN)
        _ = _ := by
          field_simp [ne_of_gt hn, ne_of_gt hu]
          <;> ring
