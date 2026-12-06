-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_10_c_v
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:47.110402+00:00
-- url     : https://prove2.me/submissions/b3cca68d-2528-4133-bfff-9692068767fb

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_10_c_v`

Title: Common rational parameter c_v.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.10, p. 92.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_c` (existential `t`); for the fixed `t` use `RNotes.PartI.Chapter03.RRDegreeTwoTheta.parameters` applied to `Entry_3_2_10.entry_3_2_10_a` (gives `R (q^2) ^ 5 = k ^ 2 * ((1 + k)/(1 - k))` for `k = R q * R (q^2) ^ 2`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: rnote states `∃ t, t ≤ √5 - 2 ∧ ...`; the node fixes `t = R q * R (q ^ 2) ^ 2`. The bound `t ≤ √5 - 2` is proved only inside `entry_3_2_10_c` (`RNotes.PartI.Chapter03.RRDegreeTwoAlgebra.U_le_M`, `RRDegreeTwoAlgebra.k_le_a`).
Difference: node `t ^ 2 * (1 + t) / (1 - t)` versus `parameters`' `k ^ 2 * ((1 + k)/(1 - k))` (ring).
Difference: extra conjuncts `0 < t`, `1 - t ≠ 0`, `ch03RRConverges q`, `ch03RRConverges (q ^ 2)`; the node's `u` is unused in this part.
Difference: platform `ch03RRReal q = Real.rpow q (1/5) * (ch03RRF q).re` versus rnote real `RNotes.PartI.Chapter02.R q` (`limUnder` of `rrApprox q`). Link: `RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_ofReal`, `RRConvergentBridge.rrApprox_tendsto_real_H_div_G`, or `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` with `RRThetaBridge.F_eq_rrUnitC`.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC H_div_G_eq_rrUnitC R_eq_rrUnit rrUnitR_cast R_pos_from_product)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

private theorem p3210cv_state (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((K q 0 (n + 1), K q 0 (n + 2)),
       (K q 1 n, K q 1 (n + 1))) := by
  induction n with
  | zero => simp [ch03Continuants, K]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((K q 0 (n + 2), K q 0 (n + 2) + q ^ (n + 2) * K q 0 (n + 1)),
         (K q 1 (n + 1), K q 1 (n + 1) + q ^ (n + 2) * K q 1 n)) =
        ((K q 0 (n + 2), K q 0 (n + 3)),
         (K q 1 (n + 1), K q 1 (n + 2)))
      have ha : K q 0 (n + 3) =
          K q 0 (n + 2) + q ^ (n + 2) * K q 0 (n + 1) := by
        simpa only [Nat.zero_add] using K_step q 0 (n + 1)
      have hb : K q 1 (n + 2) =
          K q 1 (n + 1) + q ^ (n + 2) * K q 1 n := by
        simpa only [show 1 + n + 1 = n + 2 by omega] using K_step q 1 n
      rw [ha, hb]

private theorem p3210cv_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      rrPolyH q n / rrPoly q (n + 1) := by
  rw [← K_eq_rrPolyH, ← K_eq_rrPoly]
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants, K]
  | succ n => rw [ch03Convergent, p3210cv_state q n]

private theorem p3210cv_fraction (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q ∧ ch03RRF q = rrUnitC q := by
  classical
  have he : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n + 1)) := by
    funext n
    exact p3210cv_convergent q n
  have ht : Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (𝓝 (rrUnitC q)) := by
    rw [he, ← H_div_G_eq_rrUnitC q hq]
    exact schur_quotient_tendsto q hq
  have hex : ∃ z : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 z) :=
    ⟨rrUnitC q, ht⟩
  have hv : ch03RRF q = rrUnitC q := by
    unfold ch03RRF ch03SequenceValue
    rw [dif_pos hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) ht
  refine ⟨?_, hv⟩
  unfold ch03RRConverges
  rw [hv]
  exact ht

private theorem p3210cv_real (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch03RRConverges (x : ℂ) ∧ ch03RRReal x = R x := by
  have habs : |x| < 1 := by simpa only [abs_of_pos hx0] using hx1
  have hn : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using habs
  obtain ⟨hc, hf⟩ := p3210cv_fraction (x : ℂ) hn
  refine ⟨hc, ?_⟩
  unfold ch03RRReal
  rw [hf, ← rrUnitR_cast x habs, Complex.ofReal_re]
  exact (R_eq_rrUnit x hx0 hx1).symm

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC H_div_G_eq_rrUnitC R_eq_rrUnit rrUnitR_cast R_pos_from_product)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := ch03RRReal q ^ 5
  let v : ℝ := ch03RRReal (q ^ 2) ^ 5
  let t : ℝ := ch03RRReal q * ch03RRReal (q ^ 2) ^ 2
  (0 < t) ∧
  (t ≤ Real.sqrt 5 - 2) ∧
  (ch03RRConverges (q : ℂ)) ∧
  (ch03RRConverges ((q ^ 2) : ℂ)) ∧
  ((1 - t) ≠ 0) ∧
  (v = t ^ 2 * (1 + t) / (1 - t)) := by
  dsimp only
  have hq20 : 0 < q ^ 2 := pow_pos hq 2
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ hq.le hq1 (by norm_num)
  have hq40 : 0 < (q ^ 2) ^ 2 := pow_pos hq20 2
  have hq41 : (q ^ 2) ^ 2 < 1 :=
    pow_lt_one₀ hq20.le hq21 (by norm_num)
  obtain ⟨hc, hR⟩ := p3210cv_real q hq hq1
  obtain ⟨hc2, hR2⟩ := p3210cv_real (q ^ 2) hq20 hq21
  rw [hR, hR2]
  have hu := R_pos_from_product q hq hq1
  have hv := R_pos_from_product (q ^ 2) hq20 hq21
  have hw := R_pos_from_product ((q ^ 2) ^ 2) hq40 hq41
  let k : ℝ := R q * R (q ^ 2) ^ 2
  let k2 : ℝ := R (q ^ 2) * R ((q ^ 2) ^ 2) ^ 2
  have hpar :
      0 < k ∧ k < 1 ∧
        R q ^ 5 = k * ((1 - k) / (1 + k)) ^ 2 ∧
        R (q ^ 2) ^ 5 = k ^ 2 * ((1 + k) / (1 - k)) :=
    RNotes.PartI.Chapter03.RRDegreeTwoTheta.parameters
      (R q) (R (q ^ 2)) hu hv
      (RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q hq hq1)
  obtain ⟨hk0, hk1, _hU, hV⟩ := hpar
  have hpar2 :
      0 < k2 ∧ k2 < 1 ∧
        R (q ^ 2) ^ 5 = k2 * ((1 - k2) / (1 + k2)) ^ 2 ∧
        R ((q ^ 2) ^ 2) ^ 5 = k2 ^ 2 * ((1 + k2) / (1 - k2)) :=
    RNotes.PartI.Chapter03.RRDegreeTwoTheta.parameters
      (R (q ^ 2)) (R ((q ^ 2) ^ 2)) hv hw
      (RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a (q ^ 2) hq20 hq21)
  obtain ⟨hk20, hk21, hU2, _hV2⟩ := hpar2
  have hVM : R (q ^ 2) ^ 5 ≤ RNotes.PartI.Chapter03.RRDegreeTwoAlgebra.M :=
    RNotes.PartI.Chapter03.RRDegreeTwoAlgebra.U_le_M
      k2 (R (q ^ 2) ^ 5) hk20 hk21 hU2
  have hka : k ≤ Real.sqrt 5 - 2 := by
    simpa only [RNotes.PartI.Chapter03.RRDegreeTwoAlgebra.a] using
      (RNotes.PartI.Chapter03.RRDegreeTwoAlgebra.k_le_a
        k (R (q ^ 2) ^ 5) hk0 hk1 hV hVM)
  have hden : 1 - k ≠ 0 := sub_ne_zero.mpr (ne_of_gt hk1)
  have hformula : R (q ^ 2) ^ 5 = k ^ 2 * (1 + k) / (1 - k) := by
    calc
      R (q ^ 2) ^ 5 = k ^ 2 * ((1 + k) / (1 - k)) := hV
      _ = k ^ 2 * (1 + k) / (1 - k) := by ring
  refine ⟨hk0, hka, hc, ?_, hden, hformula⟩
  simpa only [Complex.ofReal_pow] using hc2
