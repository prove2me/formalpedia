-- Prove2me | solution 1 for HarmonicFrameUncertainty.sorted_top_k_average_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:45:10.51886+00:00
-- url     : https://prove2.me/submissions/82456cf7-6e8b-4317-879a-b5c8188994c1

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_a4.hex_df.Thm_HarmonicFrameUncertainty_sorted_split_pivot
import Theorems.hex_59.hex_fe.Thm_HarmonicFrameUncertainty_sumNat_append
import Theorems.hex_a5.hex_1f.Thm_HarmonicFrameUncertainty_sumNat_ge_of_all_ge
import Theorems.hex_c8.hex_53.Thm_HarmonicFrameUncertainty_sumNat_le_of_all_le

open HarmonicFrameUncertainty

theorem solution (xs : List Nat) (k : Nat)
    (hsort : IsSortedDesc xs) (hk : k ≤ xs.length) :
    k * sumNat xs ≤ xs.length * sumNat (xs.take k) := by
  cases k with
  | zero => simp
  | succ k' =>
    let pref := xs.take (k' + 1)
    let suff := xs.drop (k' + 1)
    have hsplit : pref ++ suff = xs := List.take_append_drop (k' + 1) xs
    have hplen : pref.length = k' + 1 := by
      simp [pref, List.length_take]; omega
    have hslen : suff.length = xs.length - (k' + 1) := by
      simp [suff, List.length_drop]
    have hpne : pref ≠ [] := by
      intro heq
      have : pref.length = 0 := by simp [heq]
      omega
    have hsort' : IsSortedDesc (pref ++ suff) := by rwa [hsplit]
    obtain ⟨m, hge, hle⟩ := sorted_split_pivot pref suff hsort' hpne
    have hpref_ge : (k' + 1) * m ≤ sumNat pref := by
      rw [← hplen]; exact sumNat_ge_of_all_ge m pref hge
    have hsuff_le : sumNat suff ≤ suff.length * m :=
      sumNat_le_of_all_le m suff hle
    have hcross : (k' + 1) * sumNat suff ≤ suff.length * sumNat pref := by
      calc
        (k' + 1) * sumNat suff
            ≤ (k' + 1) * (suff.length * m) := Nat.mul_le_mul_left (k' + 1) hsuff_le
        _ = suff.length * ((k' + 1) * m) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (k' + 1) suff.length, Nat.mul_assoc]
        _ ≤ suff.length * sumNat pref := Nat.mul_le_mul_left suff.length hpref_ge
    have hsum : sumNat xs = sumNat pref + sumNat suff := by
      rw [← hsplit, sumNat_append]
    have hlen : xs.length = (k' + 1) + suff.length := by omega
    change (k' + 1) * sumNat xs ≤ xs.length * sumNat pref
    rw [hsum, hlen, Nat.mul_add (k' + 1) (sumNat pref) (sumNat suff),
        Nat.add_mul (k' + 1) suff.length (sumNat pref)]
    omega
