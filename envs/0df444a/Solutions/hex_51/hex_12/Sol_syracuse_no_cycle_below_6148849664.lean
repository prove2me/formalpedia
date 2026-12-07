-- Prove2me | solution 1 for syracuse_no_cycle_below_6148849664
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:47:35.094065+00:00
-- url     : https://prove2.me/submissions/e33cae49-f6ed-45d4-a922-a0d21bd61628

import Theorems.hex_a4.hex_65.Thm_syracuse_periodic_reaches_one
import Theorems.hex_5d.hex_3c.Thm_syracuse_no_cycle_below_1241513984
import Theorems.hex_70.hex_0f.Thm_syracuse_descent_coprime_to_six_combined_1241513984_to_1619001344
import Theorems.hex_8b.hex_53.Thm_syracuse_descent_coprime_to_six_combined_1619001344_to_1996488704
import Theorems.hex_ef.hex_06.Thm_syracuse_descent_coprime_to_six_combined_1996488704_to_2373976064
import Theorems.hex_0e.hex_b2.Thm_syracuse_descent_coprime_to_six_combined_2373976064_to_2751463424
import Theorems.hex_7b.hex_46.Thm_syracuse_descent_coprime_to_six_combined_2751463424_to_3128950784
import Theorems.hex_38.hex_ff.Thm_syracuse_descent_coprime_to_six_combined_3128950784_to_3506438144
import Theorems.hex_27.hex_83.Thm_syracuse_descent_coprime_to_six_combined_3506438144_to_3883925504
import Theorems.hex_2b.hex_c7.Thm_syracuse_descent_coprime_to_six_combined_3883925504_to_4261412864
import Theorems.hex_a6.hex_3b.Thm_syracuse_descent_coprime_to_six_combined_4261412864_to_4638900224
import Theorems.hex_3c.hex_eb.Thm_syracuse_descent_coprime_to_six_combined_4638900224_to_5016387584
import Theorems.hex_1f.hex_0a.Thm_syracuse_descent_coprime_to_six_combined_5016387584_to_5393874944
import Theorems.hex_16.hex_e7.Thm_syracuse_descent_coprime_to_six_combined_5393874944_to_5771362304
import Theorems.hex_8c.hex_b8.Thm_syracuse_descent_coprime_to_six_combined_5771362304_to_6148849664

/-
  The orbit-minimum argument is the one of the accepted Prove2me solution fdc403bd by user
  FormallyCorrect for syracuse_no_cycle_below_1241513984 (theorem 5d3c2fac), itself adapted from
  syracuse_no_cycle_below_247463936 (theorem 61375da0, CGTMoyano) and
  syracuse_no_cycle_below_twenty_million_cutoff (theorem b5e0754a, immiq); Apache-2.0 via the
  Prove2me terms. Only the interval list and the cutoff changed.
-/

private theorem band_descends (x : ℕ) (hl : 1241513984 ≤ x) (hu : x < 6148849664)
    (ho : ¬2 ∣ x) (h3 : ¬3 ∣ x) : ∃ t : ℕ, syracuseStep^[t] x < x := by
  by_cases hBand1 : x < 3506438144
  · by_cases hBand2 : x < 2373976064
    · by_cases hBand3 : x < 1619001344
      · exact syracuse_descent_coprime_to_six_combined_1241513984_to_1619001344 x (by omega) (by omega) ho h3
      · by_cases hBand4 : x < 1996488704
        · exact syracuse_descent_coprime_to_six_combined_1619001344_to_1996488704 x (by omega) (by omega) ho h3
        · exact syracuse_descent_coprime_to_six_combined_1996488704_to_2373976064 x (by omega) (by omega) ho h3
    · by_cases hBand3 : x < 2751463424
      · exact syracuse_descent_coprime_to_six_combined_2373976064_to_2751463424 x (by omega) (by omega) ho h3
      · by_cases hBand4 : x < 3128950784
        · exact syracuse_descent_coprime_to_six_combined_2751463424_to_3128950784 x (by omega) (by omega) ho h3
        · exact syracuse_descent_coprime_to_six_combined_3128950784_to_3506438144 x (by omega) (by omega) ho h3
  · by_cases hBand2 : x < 4638900224
    · by_cases hBand3 : x < 3883925504
      · exact syracuse_descent_coprime_to_six_combined_3506438144_to_3883925504 x (by omega) (by omega) ho h3
      · by_cases hBand4 : x < 4261412864
        · exact syracuse_descent_coprime_to_six_combined_3883925504_to_4261412864 x (by omega) (by omega) ho h3
        · exact syracuse_descent_coprime_to_six_combined_4261412864_to_4638900224 x (by omega) (by omega) ho h3
    · by_cases hBand3 : x < 5393874944
      · by_cases hBand4 : x < 5016387584
        · exact syracuse_descent_coprime_to_six_combined_4638900224_to_5016387584 x (by omega) (by omega) ho h3
        · exact syracuse_descent_coprime_to_six_combined_5016387584_to_5393874944 x (by omega) (by omega) ho h3
      · by_cases hBand4 : x < 5771362304
        · exact syracuse_descent_coprime_to_six_combined_5393874944_to_5771362304 x (by omega) (by omega) ho h3
        · exact syracuse_descent_coprime_to_six_combined_5771362304_to_6148849664 x (by omega) (by omega) ho h3

theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hlt : m < 6148849664)
    (hcycle : syracuseStep^[p] m = m) : m = 1 := by
  let visited (z : ℕ) := ∃ i : ℕ, syracuseStep^[i] m = z
  have hex : ∃ z, visited z := ⟨m,0,rfl⟩
  classical
  let x := Nat.find hex
  obtain ⟨i,hi⟩ := (Nat.find_spec hex : visited x)
  change syracuseStep^[i] m = x at hi
  have xmin (j : ℕ) : x ≤ syracuseStep^[j] x := by
    apply Nat.find_min' hex
    exact ⟨j+i, by rw [Function.iterate_add_apply, hi]⟩
  have hle : x ≤ m := Nat.find_min' hex (show visited m from ⟨0,rfl⟩)
  have xpos : 0 < x := by
    rw [← hi]
    cases i with
    | zero => exact hm
    | succ j => rw [Function.iterate_succ_apply']; exact Nat.ordCompl_pos 2 (by omega)
  have xcycle : syracuseStep^[p] x = x := by
    rw [← hi, ← Function.iterate_add_apply, Nat.add_comm p i, Function.iterate_add_apply, hcycle]
  by_cases small : x < 1241513984
  · exact syracuse_periodic_reaches_one m p hp hcycle
      ⟨i, hi.trans (syracuse_no_cycle_below_1241513984 x p xpos hp small xcycle)⟩
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    let y := syracuseStep^[j] x
    have hy : syracuseStep y = x := by
      rw [hj, Function.iterate_succ_apply'] at xcycle
      exact xcycle
    have ho : ¬ 2 ∣ x := by
      rw [← hy]
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*y+1 ≠ 0)
    have h3 : ¬ 3 ∣ x := by
      intro hdiv
      have he : 2^((3*y+1).factorization 2)*x = 3*y+1 := by
        rw [← hy]
        exact Nat.ordProj_mul_ordCompl_eq_self _ _
      have hd : 3 ∣ 3*y+1 := he ▸ (dvd_mul_of_dvd_right hdiv (2^((3*y+1).factorization 2)))
      omega
    obtain ⟨t,ht⟩ := band_descends x (by omega) (by omega) ho h3
    exact False.elim (Nat.not_lt_of_ge (xmin t) ht)
