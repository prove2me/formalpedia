-- Prove2me | solution 2 for AbelianRamsey.Ur_odd_r_parity_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:28:41.744863+00:00
-- url     : https://prove2.me/submissions/dfc7a403-cf1c-4805-b19c-bf97312ecd91

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_ae.hex_33.Thm_AbelianRamsey_nat_div_eq_of_bounds

open AbelianRamsey

theorem solution (a : Nat) (ha : 2 ≤ a) :
    let r := 2 * a + 1
    let i := a * (2 * a + 3)
    let m := 2 * a - 1
    ∀ j, j < r → blockWt (UrS r) (i + j * m) m = 1 := by
  intro r i m j hj
  unfold blockWt UrS
  have hP : (r - 1) * (r + 1) = 4 * (a * a) + 4 * a := by
    have hr1 : r - 1 = 2 * a := by omega
    have hr2 : r + 1 = 2 * a + 2 := by omega
    rw [hr1, hr2]
    calc (2 * a) * (2 * a + 2)
        = (2 * a) * (2 * a) + (2 * a) * 2 := Nat.mul_add (2 * a) (2 * a) 2
      _ = 2 * (a * (2 * a)) + (2 * a) * 2 := by rw [Nat.mul_assoc 2 a (2 * a)]
      _ = 2 * ((2 * a) * a) + (2 * a) * 2 := by rw [Nat.mul_comm a (2 * a)]
      _ = 2 * (2 * (a * a)) + (2 * a) * 2 := by rw [Nat.mul_assoc 2 a a]
      _ = (2 * 2) * (a * a) + (2 * a) * 2 := by rw [← Nat.mul_assoc 2 2 (a * a)]
      _ = 4 * (a * a) + 4 * a := by omega
  have htail : (r - 1) * r = 4 * (a * a) + 2 * a := by
    have hr1 : r - 1 = 2 * a := by omega
    have hr0 : r = 2 * a + 1 := rfl
    rw [hr1, hr0]
    calc (2 * a) * (2 * a + 1)
        = (2 * a) * (2 * a) + (2 * a) * 1 := Nat.mul_add (2 * a) (2 * a) 1
      _ = 2 * (a * (2 * a)) + 2 * a := by rw [Nat.mul_assoc 2 a (2 * a), Nat.mul_one]
      _ = 2 * ((2 * a) * a) + 2 * a := by rw [Nat.mul_comm a (2 * a)]
      _ = 2 * (2 * (a * a)) + 2 * a := by rw [Nat.mul_assoc 2 a a]
      _ = (2 * 2) * (a * a) + 2 * a := by rw [← Nat.mul_assoc 2 2 (a * a)]
      _ = 4 * (a * a) + 2 * a := rfl
  have hi_eq : i = 2 * (a * a) + 3 * a := by
    dsimp [i]
    rw [Nat.mul_add, Nat.mul_comm a (2 * a), Nat.mul_assoc 2 a a, Nat.mul_comm a 3]
  have hP_pos : 0 < (r - 1) * (r + 1) := by
    have : 4 ≤ a * a := Nat.mul_le_mul ha ha
    omega
  have ha2 : 4 ≤ a * a := Nat.mul_le_mul ha ha
  -- Helper identity: `k * m + k = 2 * (k * a)` (since `m + 1 = 2 * a`)
  have hkm : ∀ k, k * m + k = 2 * (k * a) := by
    intro k
    have : k * (m + 1) = k * (2 * a) := by congr 1; omega
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k (2 * a), Nat.mul_assoc, Nat.mul_comm a k] at this
    exact this
  -- Helper identity: `(a + k) * r = 2*(a*a) + a + 2*(k*a) + k`
  have hkr : ∀ k, (a + k) * r = 2 * (a * a) + a + 2 * (k * a) + k := by
    intro k
    have hr0 : r = 2 * a + 1 := rfl
    rw [hr0, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
        Nat.mul_comm a (2 * a), Nat.mul_assoc 2 a a, Nat.mul_comm k (2 * a),
        Nat.mul_assoc 2 a k, Nat.mul_comm a k]
    omega
  -- Helper identity: `k * r = 2 * (k * a) + k`
  have hkr0 : ∀ k, k * r = 2 * (k * a) + k := by
    intro k
    have hr0 : r = 2 * a + 1 := rfl
    rw [hr0, Nat.mul_add, Nat.mul_one, Nat.mul_comm k (2 * a), Nat.mul_assoc 2 a k, Nat.mul_comm a k]
  have ham : a * m + a = 2 * (a * a) := hkm a
  by_cases hj_lt : j < a - 1
  · -- `j ≤ a - 2`: BOTH `t1 = i + j*m` and `t2 = i + (j+1)*m` are strictly `< tailStart`!
    have hjm1 : j * m < a * m := by
      have : (j + 1) * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hjm2 : (j + 1) * m < a * m := by
      have : (j + 2) * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
      rw [show j + 2 = (j + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at this; omega
    have ht1_lt : i + j * m < (r - 1) * r := by omega
    have ht2_lt : i + j * m + m < (r - 1) * r := by
      have : i + j * m + m = i + (j + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have ht1_ltP : i + j * m < (r - 1) * (r + 1) := by omega
    have ht2_ltP : i + j * m + m < (r - 1) * (r + 1) := by omega
    rw [Nat.div_eq_of_lt ht1_ltP, Nat.mod_eq_of_lt ht1_ltP,
        Nat.div_eq_of_lt ht2_ltP, Nat.mod_eq_of_lt ht2_ltP]
    simp only [ht1_lt, ht2_lt, ite_true, Nat.zero_mul, Nat.zero_add]
    have hjm_eq := hkm j
    have hj1m_eq := hkm (j + 1)
    have hq1 : (i + j * m) / r = a + j := by
      apply nat_div_eq_of_bounds _ _ _ (by omega)
      · rw [hkr j]; omega
      · rw [show a + j + 1 = a + (j + 1) by omega, hkr (j + 1)]
        have : (j + 1) * a = j * a + a := by rw [Nat.add_mul, Nat.one_mul]
        omega
    have hq2 : (i + j * m + m) / r = a + j + 1 := by
      have hrew : i + j * m + m = i + (j + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hrew]
      apply nat_div_eq_of_bounds _ _ _ (by omega)
      · rw [show a + j + 1 = a + (j + 1) by omega, hkr (j + 1)]; omega
      · rw [show a + j + 1 + 1 = a + (j + 2) by omega, hkr (j + 2)]
        have h1 : (j + 2) * a = (j + 1) * a + a := by
          rw [show j + 2 = (j + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
    rw [hq1, hq2]; omega
  · by_cases hj_am1 : j = a - 1
    · -- `j = a - 1`: `t1 = tailStart - m < tailStart` (quotient `2*a - 1`), `t2 = tailStart` (wt `r - 1 = 2*a`)!
      rw [hj_am1]
      have hjm1 : (a - 1) * m + m = a * m := by
        calc (a - 1) * m + m = (a - 1) * m + 1 * m := by rw [Nat.one_mul]
          _ = ((a - 1) + 1) * m := (Nat.add_mul (a - 1) 1 m).symm
          _ = a * m := by rw [show (a - 1) + 1 = a by omega]
      have ht2_eq : i + (a - 1) * m + m = (r - 1) * r := by omega
      have ht1_lt : i + (a - 1) * m < (r - 1) * r := by omega
      have ht1_ltP : i + (a - 1) * m < (r - 1) * (r + 1) := by omega
      have ht2_ltP : i + (a - 1) * m + m < (r - 1) * (r + 1) := by omega
      have hnot_lt2 : ¬ (i + (a - 1) * m + m < (r - 1) * r) := by omega
      have hnot_eq2 : i + (a - 1) * m + m ≠ (r - 1) * (r + 1) - 1 := by omega
      rw [Nat.div_eq_of_lt ht1_ltP, Nat.mod_eq_of_lt ht1_ltP,
          Nat.div_eq_of_lt ht2_ltP, Nat.mod_eq_of_lt ht2_ltP]
      simp only [ht1_lt, hnot_lt2, hnot_eq2, ite_true, ite_false, Nat.zero_mul, Nat.zero_add]
      have hq1 : (i + (a - 1) * m) / r = 2 * a - 1 := by
        apply nat_div_eq_of_bounds _ _ _ (by omega)
        · have h1 := hkr (a - 1)
          have h2 : a + (a - 1) = 2 * a - 1 := by omega
          rw [h2] at h1
          have h3 := hkm (a - 1)
          omega
        · have h1 := hkr a
          have h2 : a + a = 2 * a - 1 + 1 := by omega
          rw [← h2, h1]; omega
      rw [hq1]; omega
    · by_cases hja : j = a
      · -- `j = a`: `t1 = tailStart` (wt `r - 1`), `t2 = P - 1` (wt `r`)!
        rw [hja]
        have ht1_eq : i + a * m = (r - 1) * r := by omega
        have ht2_eq : i + a * m + m = (r - 1) * (r + 1) - 1 := by omega
        have ht1_ltP : i + a * m < (r - 1) * (r + 1) := by omega
        have ht2_ltP : i + a * m + m < (r - 1) * (r + 1) := by omega
        have hn1 : ¬ (i + a * m < (r - 1) * r) := by omega
        have hn1b : i + a * m ≠ (r - 1) * (r + 1) - 1 := by omega
        have hn2 : ¬ ((r - 1) * (r + 1) - 1 < (r - 1) * r) := by omega
        rw [Nat.div_eq_of_lt ht1_ltP, Nat.mod_eq_of_lt ht1_ltP,
            Nat.div_eq_of_lt ht2_ltP, Nat.mod_eq_of_lt ht2_ltP]
        simp only [hn1, hn1b, ht2_eq, hn2, ite_true, ite_false, Nat.zero_mul, Nat.zero_add]
        omega
      · by_cases hja1 : j = a + 1
        · -- `j = a + 1`: `t1 = P - 1` (wt `r`), `t2 = P + (2*a - 2)` (wt `r + 1`)!
          rw [hja1]
          have ha1m : (a + 1) * m = a * m + m := by rw [Nat.add_mul, Nat.one_mul]
          have ht1_eq : i + (a + 1) * m = (r - 1) * (r + 1) - 1 := by omega
          have ht1_ltP : i + (a + 1) * m < (r - 1) * (r + 1) := by omega
          have ht2_eq : i + (a + 1) * m + m = (r - 1) * (r + 1) + (2 * a - 2) := by omega
          have hrem_ltP : 2 * a - 2 < (r - 1) * (r + 1) := by omega
          have hrem_ltt : 2 * a - 2 < (r - 1) * r := by omega
          have hn1 : ¬ ((r - 1) * (r + 1) - 1 < (r - 1) * r) := by omega
          have hd2 : (i + (a + 1) * m + m) / ((r - 1) * (r + 1)) = 1 := by
            rw [ht2_eq, Nat.add_div_left _ hP_pos, Nat.div_eq_of_lt hrem_ltP]
          have hm2 : (i + (a + 1) * m + m) % ((r - 1) * (r + 1)) = 2 * a - 2 := by
            rw [ht2_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hrem_ltP]
          rw [Nat.div_eq_of_lt ht1_ltP, Nat.mod_eq_of_lt ht1_ltP, hd2, hm2]
          simp only [ht1_eq, hn1, hrem_ltt, ite_true, ite_false, Nat.zero_mul, Nat.zero_add,
                     Nat.one_mul, Nat.div_eq_of_lt (show 2 * a - 2 < r by omega)]
          omega
        · -- `a + 2 ≤ j ≤ 2*a`: set `k = j - (a + 1) ∈ [1, a - 1]`, both wrap into `q = 1`!
          let k := j - (a + 1)
          have hk1 : 1 ≤ k := by omega
          have hka : k ≤ a - 1 := by omega
          have hj_eq : j = (a + 1) + k := by omega
          have hjm_split : j * m = a * m + m + k * m := by
            rw [hj_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have hkm1 : (k - 1) * m + m = k * m := by
            calc (k - 1) * m + m = (k - 1) * m + 1 * m := by rw [Nat.one_mul]
              _ = ((k - 1) + 1) * m := (Nat.add_mul (k - 1) 1 m).symm
              _ = k * m := by rw [show (k - 1) + 1 = k by omega]
          have ht1_eq : i + j * m = (r - 1) * (r + 1) + ((2 * a - 2) + (k - 1) * m) := by omega
          have ht2_eq : i + j * m + m = (r - 1) * (r + 1) + ((2 * a - 2) + k * m) := by omega
          have hkm_le : k * m ≤ (a - 1) * m := Nat.mul_le_mul_right m hka
          have ham1 : (a - 1) * m + m = a * m := by
            calc (a - 1) * m + m = (a - 1) * m + 1 * m := by rw [Nat.one_mul]
              _ = ((a - 1) + 1) * m := (Nat.add_mul (a - 1) 1 m).symm
              _ = a * m := by rw [show (a - 1) + 1 = a by omega]
          have hr2_ltt : (2 * a - 2) + k * m < (r - 1) * r := by omega
          have hr1_ltt : (2 * a - 2) + (k - 1) * m < (r - 1) * r := by omega
          have hr2_ltP : (2 * a - 2) + k * m < (r - 1) * (r + 1) := by omega
          have hr1_ltP : (2 * a - 2) + (k - 1) * m < (r - 1) * (r + 1) := by omega
          have hd1 : (i + j * m) / ((r - 1) * (r + 1)) = 1 := by
            rw [ht1_eq, Nat.add_div_left _ hP_pos, Nat.div_eq_of_lt hr1_ltP]
          have hm1 : (i + j * m) % ((r - 1) * (r + 1)) = (2 * a - 2) + (k - 1) * m := by
            rw [ht1_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hr1_ltP]
          have hd2 : (i + j * m + m) / ((r - 1) * (r + 1)) = 1 := by
            rw [ht2_eq, Nat.add_div_left _ hP_pos, Nat.div_eq_of_lt hr2_ltP]
          have hm2 : (i + j * m + m) % ((r - 1) * (r + 1)) = (2 * a - 2) + k * m := by
            rw [ht2_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hr2_ltP]
          rw [hd1, hm1, hd2, hm2]
          simp only [hr1_ltt, hr2_ltt, ite_true, Nat.one_mul]
          have hkm_eq := hkm k
          have hkm1_eq := hkm (k - 1)
          have hq1 : ((2 * a - 2) + (k - 1) * m) / r = k - 1 := by
            apply nat_div_eq_of_bounds _ _ _ (by omega)
            · rw [hkr0 (k - 1)]; omega
            · rw [show k - 1 + 1 = k by omega, hkr0 k]
              have hka_eq : k * a = (k - 1) * a + a := by
                calc k * a = ((k - 1) + 1) * a := congrArg (· * a) (by omega)
                  _ = (k - 1) * a + a := by rw [Nat.add_mul, Nat.one_mul]
              omega
          have hq2 : ((2 * a - 2) + k * m) / r = k := by
            apply nat_div_eq_of_bounds _ _ _ (by omega)
            · rw [hkr0 k]; omega
            · rw [hkr0 (k + 1)]
              have : (k + 1) * a = k * a + a := by rw [Nat.add_mul, Nat.one_mul]
              omega
          rw [hq1, hq2]; omega
