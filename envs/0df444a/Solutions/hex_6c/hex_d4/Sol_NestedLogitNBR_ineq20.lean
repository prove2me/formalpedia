-- Prove2me | solution 1 for NestedLogitNBR.ineq20
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:16.362168+00:00
-- url     : https://prove2.me/submissions/d117930f-1064-4b24-ad15-4fd1c4206641

import Mathlib
import Definitions.hex_41.hex_90.Def_NestedLogitNBR_prefWeight
import Definitions.hex_42.hex_9c.Def_NestedLogitNBR_nbr
import Definitions.hex_e3.hex_f7.Def_NestedLogitNBR_revSum
import Definitions.hex_94.hex_e1.Def_NestedLogitNBR_nestRevenue
import Definitions.hex_55.hex_e5.Def_NestedLogitNBR_nestAttraction

open NestedLogitNBR

private lemma fractional_bound {q R w p g x y ρ : ℝ}
    (hq : 0 < q) (hw : 0 ≤ w) (hp : 0 ≤ p) (havg : p * q ≤ R)
    (hg : 0 ≤ g) (hy : 0 ≤ y) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hk : (q + w) ^ g * ((R + p * w) / (q + w) - x) ≤ y) :
    (q + w * ρ) ^ g * ((R + p * w * ρ) / (q + w * ρ) -
      R / q / ((R + p * w) / (q + w)) * x) ≤ R / q / ((R + p * w) / (q + w)) * y := by
  let b := (R + p * w) / (q + w)
  let a := R / q / b
  have hR := (mul_nonneg hp hq.le).trans havg
  have hfull := add_pos_of_pos_of_nonneg hq hw
  have hpart := add_pos_of_pos_of_nonneg hq (mul_nonneg hw hρ.1)
  have hb : 0 ≤ b := div_nonneg (add_nonneg hR (mul_nonneg hp hw)) hfull.le
  have ha : 0 ≤ a := div_nonneg (div_nonneg hR hq.le) hb
  have hab : a * b = R / q := by
    rcases hR.eq_or_lt with h | h
    · simp [a, ← h]
    · have hpos : 0 < b := div_pos (add_pos_of_pos_of_nonneg h (mul_nonneg hp hw)) hfull
      exact div_mul_cancel₀ _ hpos.ne'
  have hrev : (R + p * w * ρ) / (q + w * ρ) ≤ a * b := by
    rw [hab, div_le_div_iff₀ hpart hq]
    calc
      _ = R * q + p * q * (w * ρ) := by ring
      _ ≤ R * q + R * (w * ρ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right havg (mul_nonneg hw hρ.1))
      _ = _ := by ring
  have hbound : (q + w * ρ) ^ g * (b - x) ≤ y := by
    rcases le_total (b - x) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hpart.le _) h).trans hy
    · have hwρ : w * ρ ≤ w := mul_le_of_le_one_right hw hρ.2
      have hpow := Real.rpow_le_rpow hpart.le (add_le_add le_rfl hwρ) hg
      exact (mul_le_mul_of_nonneg_right hpow h).trans hk
  calc
    _ ≤ (q + w * ρ) ^ g * (a * b - a * x) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hrev le_rfl) (Real.rpow_nonneg hpart.le _)
    _ = a * ((q + w * ρ) ^ g * (b - x)) := by rw [← mul_sub, mul_left_comm]
    _ ≤ a * y := mul_le_mul_of_nonneg_left hbound ha

theorem solution {m n : ℕ} (r v : Fin m → Fin n → ℝ) (γ : Fin m → ℝ) (i : Fin m)
    (hv : ∀ j, 0 ≤ v i j) (hr : ∀ j, 0 ≤ r i j) (hord : Antitone (r i)) (hγ : 0 ≤ γ i)
    (x yi : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ yi) (k : Fin n)
    (hk : nestAttraction v γ i (nbr (k.val + 1)) * (nestRevenue r v i (nbr (k.val + 1)) - x) ≤ yi)
    (hq : 0 < prefWeight v i (nbr k.val)) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (prefWeight v i (nbr k.val) + v i k * ρ) ^ γ i *
        ((revSum r v i k.val + r i k * v i k * ρ) / (prefWeight v i (nbr k.val) + v i k * ρ) -
          nestRevenue r v i (nbr k.val) / nestRevenue r v i (nbr (k.val + 1)) * x) ≤
      nestRevenue r v i (nbr k.val) / nestRevenue r v i (nbr (k.val + 1)) * yi := by
  have hins : (nbr (k.val + 1) : Finset (Fin n)) = insert k (nbr k.val) := by
    ext j
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  have hnot : k ∉ nbr k.val := by simp [nbr]
  have hw : prefWeight v i (nbr (k.val + 1)) = prefWeight v i (nbr k.val) + v i k := by
    unfold prefWeight
    rw [hins, Finset.sum_insert hnot, add_comm]
  have hrev : nestRevenue r v i (nbr (k.val + 1)) =
      (revSum r v i k.val + r i k * v i k) / (prefWeight v i (nbr k.val) + v i k) := by
    unfold nestRevenue revSum
    rw [hw, hins, Finset.sum_insert hnot, add_comm (r i k * v i k)]
  have havg : r i k * prefWeight v i (nbr k.val) ≤ revSum r v i k.val := by
    unfold prefWeight revSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_right (hord (Fin.le_iff_val_le_val.mpr hjk.le)) (hv j)
  rw [nestAttraction, hw, if_neg (add_pos_of_pos_of_nonneg hq (hv k)).ne', hrev] at hk
  rw [hrev]
  exact fractional_bound hq (hv k) (hr k) havg hγ hy hρ hk
