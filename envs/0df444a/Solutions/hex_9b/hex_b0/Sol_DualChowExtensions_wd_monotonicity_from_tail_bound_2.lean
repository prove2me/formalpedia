-- Prove2me | solution 2 for DualChowExtensions.wd_monotonicity_from_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:18:03.201207+00:00
-- url     : https://prove2.me/submissions/c424f596-775d-424b-b46f-d7ec18ee73c1

import Mathlib
import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution
    (Ψ ψ : Nat → Int) (j tailLen : Nat) (T_upper : Int)
    (hΨ_nn : 0 ≤ Ψ (j + 1))
    (hψ_j_nn : 0 ≤ ψ j)
    (hψ_dec : ψ (j + 1) ≤ ψ j)
    (hΨ_dec : Ψ (j + 1) ≤ Ψ j)
    (hΨ_ge_ψ_jp : ψ (j + 1) ≤ Ψ (j + 1))
    (hP_nn : ∀ k, k < j → 0 ≤ ψ k)
    (hT_nn : 0 ≤ sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen)
    (hT_le : sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen ≤ T_upper)
    (hQuad : (Ψ j - Ψ (j + 1)) * T_upper ≤ Ψ (j + 1) * Ψ (j + 1)) :
    let Pj := sumPrefix ψ j
    let T := sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen
    let wj := Ψ j + Pj
    let wjp := Ψ (j + 1) + Pj + ψ j
    let dj := Ψ j + (Ψ (j + 1) - ψ (j + 1)) + T
    let djp := Ψ (j + 1) + T
    wj * djp ≤ wjp * dj := by
  intro Pj T wj wjp dj djp
  have hP : 0 ≤ Pj := by
    have : ∀ n, n ≤ j → 0 ≤ sumPrefix ψ n := by
      intro n
      induction n with
      | zero => intro _; simp [sumPrefix]
      | succ n ih =>
        intro h
        have := ih (by omega)
        have := hP_nn n (by omega)
        simp only [sumPrefix]; omega
    exact this j le_rfl
  simp only [wj, wjp, dj, djp]
  have hT0 : 0 ≤ T := hT_nn
  have hTu : T ≤ T_upper := hT_le
  have e1 := mul_nonneg (sub_nonneg.2 hΨ_dec) (sub_nonneg.2 hTu)
  have e2 := mul_nonneg (sub_nonneg.2 hψ_dec) hΨ_nn
  have e3 := mul_nonneg hψ_j_nn (sub_nonneg.2 hΨ_dec)
  have e4 := mul_nonneg (sub_nonneg.2 hΨ_ge_ψ_jp) hP
  have e5 := mul_nonneg (sub_nonneg.2 hΨ_ge_ψ_jp) hψ_j_nn
  have e6 := mul_nonneg hP (sub_nonneg.2 hΨ_dec)
  have e7 := mul_nonneg hψ_j_nn hT0
  nlinarith [e1, e2, e3, e4, e5, e6, e7]
