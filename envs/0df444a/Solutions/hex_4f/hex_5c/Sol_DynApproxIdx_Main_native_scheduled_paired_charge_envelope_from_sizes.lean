-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_paired_charge_envelope_from_sizes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:01:12.956339+00:00
-- url     : https://prove2.me/submissions/9022ffe7-ce9f-4034-af23-716465624cd2

import Definitions.hex_ef.hex_64.Def_DynApproxIdx_Main_NativeScheduledPairedChargeEnvelopeFromSizes
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_42.hex_64.Thm_DynApproxIdx_Main_native_published_old_charge

open DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch
open NativeReadyWindowSize NativePublishedOldCount NativePublishedOldCharge
open NativeScheduledPairedChargeEnvelopeFromSizes

theorem solution :
    NativeScheduledPairedChargeEnvelopeFromSizes.Spec := by
  intro bits σ B top root H M rawOld rawNew e x y w side t L c words start root' L' g d
    hold hpub hNext hOldText hNewSize hedge
  let M' := count (t 0) + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4
  have hcount : ∀ j, j < H → count (t j) ≤ count (t 0)+j*(rawOld+2*H+2) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjlt : j < H := by omega
      have hprev := ih hjlt
      have holdj := hold j hjlt
      have hpubj := hpub j hjlt
      have hstep := native_published_old_count σ B top root (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) holdj
        (words j) (start j) (root' j) (L' j) (g j) (d j) hpubj
      have hsize := native_ready_window_size σ B top root .old (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) holdj
      have htext := hOldText j hjlt
      rcases hedge j hjlt with ⟨hlower, hupper⟩
      have hOldBound : (x j).size (e j) ≤ rawOld+2*H+2 := by omega
      rw [hNext j (by omega)]
      calc
        count (pack (t j) ((x j).rows (e j) (side j))).2 ≤ count (t j)+(x j).size (e j) := hstep
        _ ≤ (count (t 0)+j*(rawOld+2*H+2))+(rawOld+2*H+2) := Nat.add_le_add hprev hOldBound
        _ = count (t 0)+(j+1)*(rawOld+2*H+2) := by simp [Nat.succ_mul, Nat.add_assoc]
  have hM : ∀ j, j < H → count (t j)+(x j).size (e j)+(y j).size (e j) ≤ M' := by
    intro j hj
    have hcountj := hcount j hj
    have holdj := hold j hj
    have hOldSize := native_ready_window_size σ B top root .old (e j) (x j)
      (w j) (side j) (t j) (L j) (c j) holdj
    have hOldText' := hOldText j hj
    have hNewSize' := hNewSize j hj
    rcases hedge j hj with ⟨hlower, hupper⟩
    have hOldBound : (x j).size (e j) ≤ rawOld+2*j+2 := by omega
    have hMul : j*(rawOld+2*H+2) ≤ H*(rawOld+2*H+2) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    dsimp [M']
    omega
  have eachBound (j : ℕ) (hj : j < H) :
      wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j) +
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) ≤
          wordCharge M'*(rawOld+rawNew+4*H+4) := by
    have holdj := hold j hj
    have hpubj := hpub j hj
    rcases hedge j hj with ⟨_, _⟩
    have hOldSize := native_ready_window_size σ B top root .old (e j) (x j)
      (w j) (side j) (t j) (L j) (c j) holdj
    have hOldText' := hOldText j hj
    have hNewBound := hNewSize j hj
    have hParameters := hM j hj
    have hOldN : count (t j)+(x j).size (e j) ≤ M' := by omega
    have hOldLog : logBound (count (t j)+(x j).size (e j)) ≤ logBound M' := by
      unfold logBound
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hOldPow := Nat.pow_le_pow_left hOldLog 2
    have hOldCharge : wordCharge (count (t j)+(x j).size (e j)) ≤ wordCharge M' := by
      unfold wordCharge
      exact Nat.mul_le_mul_left 1120 hOldPow
    have hNewCharge := native_published_old_charge σ B top root (e j) (x j) (y j)
      (w j) (side j) (t j) (L j) (c j) holdj (words j) (start j) (root' j)
      (L' j) (g j) (d j) hpubj
    have hNewLog : logBound (count (t j)+(x j).size (e j)+(y j).size (e j)) ≤ logBound M' := by
      unfold logBound
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hNewPow := Nat.pow_le_pow_left hNewLog 2
    have hNewBaseCharge : wordCharge (count (t j)+(x j).size (e j)+(y j).size (e j)) ≤ wordCharge M' := by
      unfold wordCharge
      exact Nat.mul_le_mul_left 1120 hNewPow
    have hOldMul := Nat.mul_le_mul_right ((x j).size (e j)) hOldCharge
    have hNewMul := Nat.mul_le_mul_right ((y j).size (e j)) hNewBaseCharge
    have hWindowCharge :
      wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j) +
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) ≤
          wordCharge M'*((x j).size (e j)+(y j).size (e j)) := by
      calc
        _ ≤ wordCharge M'*(x j).size (e j)+wordCharge M'*(y j).size (e j) :=
          Nat.add_le_add hOldMul (hNewCharge.trans hNewMul)
        _ = _ := by ring
    have hWindowSize : (x j).size (e j)+(y j).size (e j) ≤ rawOld+rawNew+4*j+4 := by omega
    calc
      _ ≤ wordCharge M'*((x j).size (e j)+(y j).size (e j)) := hWindowCharge
      _ ≤ wordCharge M'*(rawOld+rawNew+4*j+4) := Nat.mul_le_mul_left _ hWindowSize
      _ ≤ wordCharge M'*(rawOld+rawNew+4*H+4) := Nat.mul_le_mul_left _ (by omega)
  calc
    Finset.sum (Finset.range H) (fun j =>
        wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j)+
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)) ≤
      Finset.sum (Finset.range H) (fun _ => wordCharge M'*(rawOld+rawNew+4*H+4)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact eachBound j (Finset.mem_range.mp hj)
    _ = wordCharge M'*(H*(rawOld+rawNew+4*H+4)) := by simp; ring

