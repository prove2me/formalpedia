-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.walsh_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:35:44.556249+00:00
-- url     : https://prove2.me/submissions/4a795921-50e8-489a-980a-dc0c4b145beb

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_8d.hex_36.Thm_HypercubeBirkhoffGapV3_spinBit_top_hi
import Theorems.hex_f9.hex_f2.Thm_HypercubeBirkhoffGapV3_spinBit_top_lo
import Theorems.hex_d1.hex_f5.Thm_HypercubeBirkhoffGapV3_sumFin_scale
import Theorems.hex_5f.hex_58.Thm_HypercubeBirkhoffGapV3_sumFin_split_pow2
import Theorems.hex_c9.hex_3c.Thm_HypercubeBirkhoffGapV3_walshChar_shift

open HypercubeBirkhoffGapV3

theorem solution (L S T : Nat) (hS : S < 2 ^ L) (hT : T < 2 ^ L) :
    sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) =
    if S = T then (2 ^ L : Int) else 0 := by
  induction L generalizing S T with
  | zero =>
    simp at hS hT
    subst hS; subst hT
    simp [sumFin, walshChar]
  | succ L ih =>
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
    rw [hpow, sumFin_split_pow2]
    have hlo : sumFin (fun k => walshChar S k (L + 1) * walshChar T k (L + 1)) (2 ^ L) =
        sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) := by
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => walshChar S k (L + 1) * walshChar T k (L + 1)) m =
          sumFin (fun k => walshChar S k L * walshChar T k L) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [walshChar]
          rw [spinBit_top_lo m L (by omega)]
          by_cases hs : (S / 2 ^ L) % 2 = 1 <;> by_cases ht : (T / 2 ^ L) % 2 = 1 <;>
            simp only [hs, ht, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    have hhi : sumFin (fun k => walshChar S (k + 2 ^ L) (L + 1) * walshChar T (k + 2 ^ L) (L + 1)) (2 ^ L) =
        ((if (S / 2 ^ L) % 2 = 1 then (-1 : Int) else 1) * (if (T / 2 ^ L) % 2 = 1 then -1 else 1)) *
        sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) := by
      rw [← sumFin_scale]
      have hcongr : ∀ m, m ≤ 2 ^ L →
          sumFin (fun k => walshChar S (k + 2 ^ L) (L + 1) * walshChar T (k + 2 ^ L) (L + 1)) m =
          sumFin (fun k => ((if (S / 2 ^ L) % 2 = 1 then (-1 : Int) else 1) * (if (T / 2 ^ L) % 2 = 1 then -1 else 1)) *
            (walshChar S k L * walshChar T k L)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [sumFin, sumFin, ihm (by omega)]
          dsimp only [walshChar]
          rw [spinBit_top_hi m L (by omega), walshChar_shift, walshChar_shift]
          by_cases hs : (S / 2 ^ L) % 2 = 1 <;> by_cases ht : (T / 2 ^ L) % 2 = 1 <;>
            simp only [hs, ht, ↓reduceIte] <;> grind
      exact hcongr (2 ^ L) (Nat.le_refl _)
    rw [hlo, hhi]
    -- Reduce lower-L Walsh characters to S % 2^L and T % 2^L
    have hmod_walsh : ∀ X k m, m ≤ L → walshChar (X % 2 ^ L) k m = walshChar X k m := by
      intro X k m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [walshChar, ihm (by omega)]
        have hdiv : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ∣ 2 ^ (L - m) := by
          have : L - m = (L - m - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
        have hx : X = X % 2 ^ L + (X / 2 ^ L) * 2 ^ L := by
          have := Nat.div_add_mod X (2 ^ L); rw [Nat.mul_comm] at this; omega
        rcases heven with ⟨t, ht⟩
        have hq : X / 2 ^ m = (X % 2 ^ L) / 2 ^ m + (X / 2 ^ L) * (2 * t) := by
          have hmul_eq : X = X % 2 ^ L + ((X / 2 ^ L) * (2 * t)) * 2 ^ m := by
            have h1 : (X / 2 ^ L) * (2 ^ m * (2 * t)) = ((X / 2 ^ L) * (2 * t)) * 2 ^ m := by
              rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ m)]
            rw [← h1, ← ht, ← hdiv]; exact hx
          exact (congrArg (· / 2 ^ m) hmul_eq).trans (Nat.add_mul_div_right _ _ hpos)
        have hpar : (X / 2 ^ m) % 2 = ((X % 2 ^ L) / 2 ^ m) % 2 := by
          rw [hq]
          have h2 : X / 2 ^ L * (2 * t) = 2 * (X / 2 ^ L * t) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (X / 2 ^ L) 2, Nat.mul_assoc]
          rw [h2]; omega
        rw [hpar]
    have hsum_mod : sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) =
        sumFin (fun k => walshChar (S % 2 ^ L) k L * walshChar (T % 2 ^ L) k L) (2 ^ L) := by
      have hfun : (fun k => walshChar S k L * walshChar T k L) =
          (fun k => walshChar (S % 2 ^ L) k L * walshChar (T % 2 ^ L) k L) :=
        funext (fun k => by rw [hmod_walsh S k L (Nat.le_refl L), hmod_walsh T k L (Nat.le_refl L)])
      rw [hfun]
    rw [hsum_mod, ih (S % 2 ^ L) (T % 2 ^ L) (Nat.mod_lt S (Nat.pow_pos (by omega))) (Nat.mod_lt T (Nat.pow_pos (by omega)))]
    have hSq : S / 2 ^ L < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hS; omega)
    have hTq : T / 2 ^ L < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hT; omega)
    have hS01 : S / 2 ^ L = 0 ∨ S / 2 ^ L = 1 := by generalize S / 2 ^ L = q at hSq; omega
    have hT01 : T / 2 ^ L = 0 ∨ T / 2 ^ L = 1 := by generalize T / 2 ^ L = q at hTq; omega
    have hST_iff : S = T ↔ (S / 2 ^ L = T / 2 ^ L ∧ S % 2 ^ L = T % 2 ^ L) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hq, hm⟩
        rw [← Nat.div_add_mod S (2 ^ L), ← Nat.div_add_mod T (2 ^ L), hq, hm]
    have h2pow : ((2 ^ (L + 1) : Nat) : Int) = 2 * ((2 ^ L : Nat) : Int) := by
      rw [Nat.pow_succ]; push_cast; omega
    rcases hS01 with hs | hs <;> rcases hT01 with ht | ht <;> by_cases hm : S % 2 ^ L = T % 2 ^ L
    · have heq : S = T := hST_iff.mpr ⟨by omega, hm⟩
      simp only [heq, ht, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => hm (hST_iff.mp h).2
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => by have := (hST_iff.mp h).1; omega
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
    · have heq : S = T := hST_iff.mpr ⟨by omega, hm⟩
      simp only [heq, ht, ↓reduceIte]; grind
    · have hne : S ≠ T := fun h => hm (hST_iff.mp h).2
      simp only [hs, ht, hm, hne, ↓reduceIte]; grind
