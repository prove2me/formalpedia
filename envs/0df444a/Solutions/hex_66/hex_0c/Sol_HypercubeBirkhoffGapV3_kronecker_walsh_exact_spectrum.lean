-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.kronecker_walsh_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:35:22.217683+00:00
-- url     : https://prove2.me/submissions/09b7a2ca-b570-4a5e-9fae-f1d09d9a3516

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_6f.hex_be.Thm_HypercubeBirkhoffGapV3_kronKernel_shift
import Theorems.hex_f4.hex_f8.Thm_HypercubeBirkhoffGapV3_popcount_le
import Theorems.hex_8d.hex_36.Thm_HypercubeBirkhoffGapV3_spinBit_top_hi
import Theorems.hex_f9.hex_f2.Thm_HypercubeBirkhoffGapV3_spinBit_top_lo
import Theorems.hex_d1.hex_f5.Thm_HypercubeBirkhoffGapV3_sumFin_scale
import Theorems.hex_5f.hex_58.Thm_HypercubeBirkhoffGapV3_sumFin_split_pow2
import Theorems.hex_c9.hex_3c.Thm_HypercubeBirkhoffGapV3_walshChar_shift

open HypercubeBirkhoffGapV3

theorem solution (a b : Int) (S L : Nat) :
    ∀ i, sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) =
         kronEig a b S L * walshChar S i L := by
  induction L with
  | zero =>
    intro i
    simp only [Nat.pow_zero, sumFin, kronKernel, walshChar, kronEig, popcount, Int.pow_zero]
    grind
  | succ L ih =>
    intro i
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
    rw [hpow, sumFin_split_pow2]
    -- Simplify lower half (k < 2^L: spinBit k L = 1) and upper half (k + 2^L: spinBit = -1)
    have hlo : sumFin (fun k => kronKernel a b i k (L + 1) * walshChar S k (L + 1)) (2 ^ L) =
        (if spinBit i L = 1 then a else b) *
        sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) := by
      rw [← sumFin_scale]
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => kronKernel a b i k (L + 1) * walshChar S k (L + 1)) m =
          sumFin (fun k => (if spinBit i L = 1 then a else b) * (kronKernel a b i k L * walshChar S k L)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [kronKernel, walshChar]
          rw [spinBit_top_lo m L (by omega)]
          by_cases hS : (S / 2 ^ L) % 2 = 1 <;> simp only [hS, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    have hhi : sumFin (fun k => kronKernel a b i (k + 2 ^ L) (L + 1) * walshChar S (k + 2 ^ L) (L + 1)) (2 ^ L) =
        ((if spinBit i L = -1 then a else b) * (if (S / 2 ^ L) % 2 = 1 then -1 else 1)) *
        sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) := by
      rw [← sumFin_scale]
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => kronKernel a b i (k + 2 ^ L) (L + 1) * walshChar S (k + 2 ^ L) (L + 1)) m =
          sumFin (fun k => ((if spinBit i L = -1 then a else b) * (if (S / 2 ^ L) % 2 = 1 then -1 else 1)) *
            (kronKernel a b i k L * walshChar S k L)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [kronKernel, walshChar]
          rw [spinBit_top_hi m L (by omega), kronKernel_shift, walshChar_shift]
          by_cases hS : (S / 2 ^ L) % 2 = 1 <;> simp only [hS, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    rw [hlo, hhi, ih i]
    have hbit : spinBit i L = 1 ∨ spinBit i L = -1 := by
      unfold spinBit; by_cases h : (i / 2 ^ L) % 2 = 0 <;> simp [h]
    have hple := popcount_le S L
    unfold kronEig
    simp only [popcount, walshChar]
    by_cases hS : (S / 2 ^ L) % 2 = 1
    · simp only [hS, ↓reduceIte]
      have hsub : L + 1 - (popcount S L + 1) = L - popcount S L := by omega
      rw [hsub, Int.pow_succ]
      rcases hbit with hb | hb <;> rw [hb] <;> simp <;> grind
    · simp only [hS, ↓reduceIte, Nat.add_zero]
      have hsub : L + 1 - popcount S L = (L - popcount S L) + 1 := by omega
      rw [hsub, Int.pow_succ]
      rcases hbit with hb | hb <;> rw [hb] <;> simp <;> grind
