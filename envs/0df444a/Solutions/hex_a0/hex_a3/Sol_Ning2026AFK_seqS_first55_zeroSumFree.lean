-- Prove2me | solution 1 for Ning2026AFK.seqS_first55_zeroSumFree
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T16:09:08.188605+00:00
-- url     : https://prove2.me/submissions/bd2362c2-a611-497e-9351-0e2b8fb94189

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 25600000
set_option linter.unusedSimpArgs false

open Ning2026AFK

namespace Ning2026AFK

/-- One block `W = z f³ ∏ eⱼ² (eⱼ+f)³` of `seqS`: the four coordinate
equations mod 6 force the `u`-row pattern to be one of five, and the empty
pattern forces all block counts to vanish. -/
private lemma blockLemma (nz nf a1 a2 a3 b1 b2 b3 r x y : ℕ)
    (hnz : nz ≤ 1) (hnf : nf ≤ 3)
    (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2) (ha3 : a3 ≤ 2)
    (hb1 : b1 ≤ 3) (hb2 : b2 ≤ 3) (hb3 : b3 ≤ 3)
    (hr : r ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (e0 : (nz + a1 + b1 + 5 * x) % 6 = 0)
    (e1 : (nz + a2 + b2 + x + 5 * y) % 6 = 0)
    (e2 : (nz + a3 + b3 + y) % 6 = 0)
    (e3 : (4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y) % 6 = 0) :
    ((r = 0 ∧ x = 0 ∧ y = 0) ∨ (r = 1 ∧ x = 0 ∧ y = 0) ∨
      (r = 0 ∧ x = 1 ∧ y = 0) ∨ (r = 0 ∧ x = 0 ∧ y = 1) ∨
      (r = 1 ∧ x = 1 ∧ y = 1)) ∧
    (r = 0 ∧ x = 0 ∧ y = 0 → nz = 0 ∧ nf = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧
      b1 = 0 ∧ b2 = 0 ∧ b3 = 0) := by
  have e0' : nz + a1 + b1 + 5 * x = 0 ∨ nz + a1 + b1 + 5 * x = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e0
    clear e0 e1 e2 e3
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have e1' : nz + a2 + b2 + x + 5 * y = 0 ∨ nz + a2 + b2 + x + 5 * y = 6 ∨
      nz + a2 + b2 + x + 5 * y = 12 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e1
    clear e0 e1 e2 e3
    have hk2 : k ≤ 2 := by omega
    interval_cases k <;> omega
  have e2' : nz + a3 + b3 + y = 0 ∨ nz + a3 + b3 + y = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e2
    clear e0 e1 e2 e3
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have e3' : 4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 0 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 6 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 12 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 18 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 24 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 30 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e3
    clear e0 e1 e2 e3
    have hk5 : k ≤ 5 := by omega
    interval_cases k <;> omega
  clear e0 e1 e2 e3
  interval_cases r <;> interval_cases x <;> interval_cases y <;>
    rcases e0' with h0 | h0 <;> rcases e1' with h1 | h1 | h1 <;>
    rcases e2' with h2 | h2 <;>
    rcases e3' with h3 | h3 | h3 | h3 | h3 | h3 <;> omega

/-- Global case analysis on the eleven `u`-row indicators and the two
`F`-row counts: the three block patterns together with the three remaining
coordinate equations force every indicator to vanish. -/
private lemma globalLemma (r x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 F1 F2 : ℕ)
    (hr : r ≤ 1) (h66 : x66 ≤ 1) (h67 : x67 ≤ 1) (h68 : x68 ≤ 1) (h69 : x69 ≤ 1)
    (h70 : x70 ≤ 1) (h71 : x71 ≤ 1) (h72 : x72 ≤ 1) (h73 : x73 ≤ 1) (h74 : x74 ≤ 1)
    (h75 : x75 ≤ 1) (hF1 : F1 ≤ 4) (hF2 : F2 ≤ 4)
    (pat1 : (r = 0 ∧ x66 = 0 ∧ x67 = 0) ∨ (r = 1 ∧ x66 = 0 ∧ x67 = 0) ∨
      (r = 0 ∧ x66 = 1 ∧ x67 = 0) ∨ (r = 0 ∧ x66 = 0 ∧ x67 = 1) ∨
      (r = 1 ∧ x66 = 1 ∧ x67 = 1))
    (pat2 : (r = 0 ∧ x70 = 0 ∧ x71 = 0) ∨ (r = 1 ∧ x70 = 0 ∧ x71 = 0) ∨
      (r = 0 ∧ x70 = 1 ∧ x71 = 0) ∨ (r = 0 ∧ x70 = 0 ∧ x71 = 1) ∨
      (r = 1 ∧ x70 = 1 ∧ x71 = 1))
    (pat3 : (r = 0 ∧ x74 = 0 ∧ x75 = 0) ∨ (r = 1 ∧ x74 = 0 ∧ x75 = 0) ∨
      (r = 0 ∧ x74 = 1 ∧ x75 = 0) ∨ (r = 0 ∧ x74 = 0 ∧ x75 = 1) ∨
      (r = 1 ∧ x74 = 1 ∧ x75 = 1))
    (E12 : (F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69) % 6 = 0)
    (E13 : (F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73) % 6 = 0)
    (E14 : (r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75) % 6 = 0) :
    r = 0 ∧ x66 = 0 ∧ x67 = 0 ∧ x68 = 0 ∧ x69 = 0 ∧ x70 = 0 ∧ x71 = 0 ∧
      x72 = 0 ∧ x73 = 0 ∧ x74 = 0 ∧ x75 = 0 ∧ F1 = 0 ∧ F2 = 0 := by
  have E12' : F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 0 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 6 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 12 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 18 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E12
    clear E13 E14 E12
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  have E13' : F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 0 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 6 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 12 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 18 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E13
    clear E13 E14 E12
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  have E14' : r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 = 0 ∨
      r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E14
    clear E13 E14 E12
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  clear E12 E13 E14
  by_cases hr0 : r = 0
  · have hA : x66 + x67 ≤ 1 := by clear pat2 pat3; omega
    have hB : x70 + x71 ≤ 1 := by clear pat1 pat3; omega
    have hC : x74 + x75 ≤ 1 := by clear pat1 pat2; omega
    rcases E14' with hsum | hsum
    · clear pat1 pat2 pat3
      omega
    · rcases E12' with e | e | e | e <;> rcases E13' with f | f | f | f <;> omega
  · have hr1 : r = 1 := by omega
    have hA : x66 = x67 := by clear pat2 pat3; omega
    have hB : x70 = x71 := by clear pat1 pat3; omega
    have hC : x74 = x75 := by clear pat1 pat2; omega
    rcases E14' with hsum | hsum
    · clear pat1 pat2 pat3 E12' E13'
      omega
    · rcases E12' with e | e | e | e <;> rcases E13' with f | f | f | f <;> omega

/-- `seqS` is zero-sumfree. The fifteen coordinate equations are expanded
over the indicator variables of a putative zero-sum subset; each of the
three blocks `W₁, W₂, W₃` restricts its `u`-row pattern via `blockLemma`,
and `globalLemma` kills the remaining cases. -/
lemma seqS_zeroSumFree : ZeroSumFree seqS := by
  intro T hTne hsum
  classical
  set y : Fin 76 → ℕ := fun i => if i ∈ T then 1 else 0 with hydef
  have hyb : ∀ i, y i ≤ 1 := by
    intro i
    by_cases hi : i ∈ T <;> simp [y, hi]
  have hycard : T.card = ∑ i, y i := by
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [y, hi]
    · intro i _ hi
      simp [y, hi]
  have hTpos : 1 ≤ ∑ i, y i := by
    rw [← hycard]
    exact Finset.card_pos.mpr hTne
  have hb_nf1 : y 1 + y 2 + y 3 ≤ 3 := by
    have h1 := hyb 1; have h2 := hyb 2; have h3 := hyb 3; omega
  have hb_a11 : y 4 + y 5 ≤ 2 := by
    have h1 := hyb 4; have h2 := hyb 5; omega
  have hb_b11 : y 6 + y 7 + y 8 ≤ 3 := by
    have h1 := hyb 6; have h2 := hyb 7; have h3 := hyb 8; omega
  have hb_a12 : y 9 + y 10 ≤ 2 := by
    have h1 := hyb 9; have h2 := hyb 10; omega
  have hb_b12 : y 11 + y 12 + y 13 ≤ 3 := by
    have h1 := hyb 11; have h2 := hyb 12; have h3 := hyb 13; omega
  have hb_a13 : y 14 + y 15 ≤ 2 := by
    have h1 := hyb 14; have h2 := hyb 15; omega
  have hb_b13 : y 16 + y 17 + y 18 ≤ 3 := by
    have h1 := hyb 16; have h2 := hyb 17; have h3 := hyb 18; omega
  have hb_nf2 : y 20 + y 21 + y 22 ≤ 3 := by
    have h1 := hyb 20; have h2 := hyb 21; have h3 := hyb 22; omega
  have hb_a21 : y 23 + y 24 ≤ 2 := by
    have h1 := hyb 23; have h2 := hyb 24; omega
  have hb_b21 : y 25 + y 26 + y 27 ≤ 3 := by
    have h1 := hyb 25; have h2 := hyb 26; have h3 := hyb 27; omega
  have hb_a22 : y 28 + y 29 ≤ 2 := by
    have h1 := hyb 28; have h2 := hyb 29; omega
  have hb_b22 : y 30 + y 31 + y 32 ≤ 3 := by
    have h1 := hyb 30; have h2 := hyb 31; have h3 := hyb 32; omega
  have hb_a23 : y 33 + y 34 ≤ 2 := by
    have h1 := hyb 33; have h2 := hyb 34; omega
  have hb_b23 : y 35 + y 36 + y 37 ≤ 3 := by
    have h1 := hyb 35; have h2 := hyb 36; have h3 := hyb 37; omega
  have hb_nf3 : y 39 + y 40 + y 41 ≤ 3 := by
    have h1 := hyb 39; have h2 := hyb 40; have h3 := hyb 41; omega
  have hb_a31 : y 42 + y 43 ≤ 2 := by
    have h1 := hyb 42; have h2 := hyb 43; omega
  have hb_b31 : y 44 + y 45 + y 46 ≤ 3 := by
    have h1 := hyb 44; have h2 := hyb 45; have h3 := hyb 46; omega
  have hb_a32 : y 47 + y 48 ≤ 2 := by
    have h1 := hyb 47; have h2 := hyb 48; omega
  have hb_b32 : y 49 + y 50 + y 51 ≤ 3 := by
    have h1 := hyb 49; have h2 := hyb 50; have h3 := hyb 51; omega
  have hb_a33 : y 52 + y 53 ≤ 2 := by
    have h1 := hyb 52; have h2 := hyb 53; omega
  have hb_b33 : y 54 + y 55 + y 56 ≤ 3 := by
    have h1 := hyb 54; have h2 := hyb 55; have h3 := hyb 56; omega
  have hb_F1 : y 57 + y 58 + y 59 + y 60 ≤ 4 := by
    have h1 := hyb 57; have h2 := hyb 58; have h3 := hyb 59; have h4 := hyb 60; omega
  have hb_F2 : y 61 + y 62 + y 63 + y 64 ≤ 4 := by
    have h1 := hyb 61; have h2 := hyb 62; have h3 := hyb 63; have h4 := hyb 64; omega
  have hvcast : ∀ a : ZMod 6, ((a.val : ℕ) : ZMod 6) = a := by intro a; simp
  have hnat : ∀ j : Fin 15, (∑ i, y i * (seqS i j).val) % 6 = 0 := by
    intro j
    have hj : (∑ i ∈ T, seqS i j) = 0 := by
      have hcc := congrFun hsum j
      rwa [Finset.sum_apply] at hcc
    have hcast : ((∑ i, y i * (seqS i j).val : ℕ) : ZMod 6) =
        ∑ i ∈ T, seqS i j := by
      rw [Nat.cast_sum]
      have hterm : ∀ i, ((y i * (seqS i j).val : ℕ) : ZMod 6) =
          if i ∈ T then seqS i j else 0 := by
        intro i
        by_cases hi : i ∈ T <;> simp [y, hi, hvcast]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_mem,
        Finset.univ_inter]
    have hdvd : 6 ∣ (∑ i, y i * (seqS i j).val) :=
      (ZMod.natCast_eq_zero_iff _ 6).mp (by rw [hcast]; exact hj)
    obtain ⟨k, hk⟩ := hdvd
    omega
  have v1 : ((1 : ZMod 6).val) = 1 := by decide
  have v2 : ((2 : ZMod 6).val) = 2 := by decide
  have v3 : ((3 : ZMod 6).val) = 3 := by decide
  have v4 : ((4 : ZMod 6).val) = 4 := by decide
  have v5 : ((5 : ZMod 6).val) = 5 := by decide
  have exp0 : (∑ i, y i * (seqS i 0).val) =
      y 0 + y 4 + y 5 + y 6 + y 7 + y 8 + 5 * y 66 := by
    have hzero0 : ∀ i, i ∉ ({0, 4, 5, 6, 7, 8, 66} : Finset (Fin 76)) → (seqS i 0).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 0).val) = ∑ i ∈ ({0, 4, 5, 6, 7, 8, 66} : Finset (Fin 76)), y i * (seqS i 0).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero0 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp1 : (∑ i, y i * (seqS i 1).val) =
      y 0 + y 9 + y 10 + y 11 + y 12 + y 13 + y 66 + 5 * y 67 := by
    have hzero1 : ∀ i, i ∉ ({0, 9, 10, 11, 12, 13, 66, 67} : Finset (Fin 76)) → (seqS i 1).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 1).val) = ∑ i ∈ ({0, 9, 10, 11, 12, 13, 66, 67} : Finset (Fin 76)), y i * (seqS i 1).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero1 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp2 : (∑ i, y i * (seqS i 2).val) =
      y 0 + y 14 + y 15 + y 16 + y 17 + y 18 + y 67 := by
    have hzero2 : ∀ i, i ∉ ({0, 14, 15, 16, 17, 18, 67} : Finset (Fin 76)) → (seqS i 2).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 2).val) = ∑ i ∈ ({0, 14, 15, 16, 17, 18, 67} : Finset (Fin 76)), y i * (seqS i 2).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero2 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp3 : (∑ i, y i * (seqS i 3).val) =
      4 * y 0 + y 1 + y 2 + y 3 + y 6 + y 7 + y 8 + y 11 + y 12 + y 13 +
        y 16 + y 17 + y 18 + 5 * y 65 + 5 * y 66 + 5 * y 67 := by
    have hzero3 : ∀ i, i ∉ ({0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 65, 66, 67} : Finset (Fin 76)) → (seqS i 3).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 3).val) = ∑ i ∈ ({0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 65, 66, 67} : Finset (Fin 76)), y i * (seqS i 3).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero3 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp4 : (∑ i, y i * (seqS i 4).val) =
      y 19 + y 23 + y 24 + y 25 + y 26 + y 27 + 5 * y 70 := by
    have hzero4 : ∀ i, i ∉ ({19, 23, 24, 25, 26, 27, 70} : Finset (Fin 76)) → (seqS i 4).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 4).val) = ∑ i ∈ ({19, 23, 24, 25, 26, 27, 70} : Finset (Fin 76)), y i * (seqS i 4).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero4 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp5 : (∑ i, y i * (seqS i 5).val) =
      y 19 + y 28 + y 29 + y 30 + y 31 + y 32 + y 70 + 5 * y 71 := by
    have hzero5 : ∀ i, i ∉ ({19, 28, 29, 30, 31, 32, 70, 71} : Finset (Fin 76)) → (seqS i 5).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 5).val) = ∑ i ∈ ({19, 28, 29, 30, 31, 32, 70, 71} : Finset (Fin 76)), y i * (seqS i 5).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero5 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp6 : (∑ i, y i * (seqS i 6).val) =
      y 19 + y 33 + y 34 + y 35 + y 36 + y 37 + y 71 := by
    have hzero6 : ∀ i, i ∉ ({19, 33, 34, 35, 36, 37, 71} : Finset (Fin 76)) → (seqS i 6).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 6).val) = ∑ i ∈ ({19, 33, 34, 35, 36, 37, 71} : Finset (Fin 76)), y i * (seqS i 6).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero6 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp7 : (∑ i, y i * (seqS i 7).val) =
      4 * y 19 + y 20 + y 21 + y 22 + y 25 + y 26 + y 27 + y 30 + y 31 + y 32 +
        y 35 + y 36 + y 37 + 5 * y 65 + 5 * y 70 + 5 * y 71 := by
    have hzero7 : ∀ i, i ∉ ({19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 35, 36, 37, 65, 70, 71} : Finset (Fin 76)) → (seqS i 7).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 7).val) = ∑ i ∈ ({19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 35, 36, 37, 65, 70, 71} : Finset (Fin 76)), y i * (seqS i 7).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero7 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp8 : (∑ i, y i * (seqS i 8).val) =
      y 38 + y 42 + y 43 + y 44 + y 45 + y 46 + 5 * y 74 := by
    have hzero8 : ∀ i, i ∉ ({38, 42, 43, 44, 45, 46, 74} : Finset (Fin 76)) → (seqS i 8).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 8).val) = ∑ i ∈ ({38, 42, 43, 44, 45, 46, 74} : Finset (Fin 76)), y i * (seqS i 8).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero8 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp9 : (∑ i, y i * (seqS i 9).val) =
      y 38 + y 47 + y 48 + y 49 + y 50 + y 51 + y 74 + 5 * y 75 := by
    have hzero9 : ∀ i, i ∉ ({38, 47, 48, 49, 50, 51, 74, 75} : Finset (Fin 76)) → (seqS i 9).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 9).val) = ∑ i ∈ ({38, 47, 48, 49, 50, 51, 74, 75} : Finset (Fin 76)), y i * (seqS i 9).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero9 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp10 : (∑ i, y i * (seqS i 10).val) =
      y 38 + y 52 + y 53 + y 54 + y 55 + y 56 + y 75 := by
    have hzero10 : ∀ i, i ∉ ({38, 52, 53, 54, 55, 56, 75} : Finset (Fin 76)) → (seqS i 10).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 10).val) = ∑ i ∈ ({38, 52, 53, 54, 55, 56, 75} : Finset (Fin 76)), y i * (seqS i 10).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero10 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp11 : (∑ i, y i * (seqS i 11).val) =
      4 * y 38 + y 39 + y 40 + y 41 + y 44 + y 45 + y 46 + y 49 + y 50 + y 51 +
        y 54 + y 55 + y 56 + 5 * y 65 + 5 * y 74 + 5 * y 75 := by
    have hzero11 : ∀ i, i ∉ ({38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 55, 56, 65, 74, 75} : Finset (Fin 76)) → (seqS i 11).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 11).val) = ∑ i ∈ ({38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 55, 56, 65, 74, 75} : Finset (Fin 76)), y i * (seqS i 11).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero11 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp12 : (∑ i, y i * (seqS i 12).val) =
      y 57 + y 58 + y 59 + y 60 + 5 * y 65 + 3 * y 66 + 3 * y 67 + 2 * y 68 +
        2 * y 69 := by
    have hzero12 : ∀ i, i ∉ ({57, 58, 59, 60, 65, 66, 67, 68, 69} : Finset (Fin 76)) → (seqS i 12).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 12).val) = ∑ i ∈ ({57, 58, 59, 60, 65, 66, 67, 68, 69} : Finset (Fin 76)), y i * (seqS i 12).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero12 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp13 : (∑ i, y i * (seqS i 13).val) =
      y 61 + y 62 + y 63 + y 64 + 5 * y 65 + 3 * y 70 + 3 * y 71 + 2 * y 72 +
        2 * y 73 := by
    have hzero13 : ∀ i, i ∉ ({61, 62, 63, 64, 65, 70, 71, 72, 73} : Finset (Fin 76)) → (seqS i 13).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 13).val) = ∑ i ∈ ({61, 62, 63, 64, 65, 70, 71, 72, 73} : Finset (Fin 76)), y i * (seqS i 13).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero13 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp14 : (∑ i, y i * (seqS i 14).val) =
      y 65 + y 66 + y 67 + y 68 + y 69 + y 70 + y 71 + y 72 + y 73 + y 74 +
        y 75 := by
    have hzero14 : ∀ i, i ∉ ({65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset (Fin 76)) → (seqS i 14).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 14).val) = ∑ i ∈ ({65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset (Fin 76)), y i * (seqS i 14).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero14 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have E0 : (y 0 + (y 4 + y 5) + (y 6 + y 7 + y 8) + 5 * y 66) % 6 = 0 := by
    have h := hnat 0; rw [exp0] at h; omega
  have E1 : (y 0 + (y 9 + y 10) + (y 11 + y 12 + y 13) + y 66 + 5 * y 67) % 6 = 0 := by
    have h := hnat 1; rw [exp1] at h; omega
  have E2 : (y 0 + (y 14 + y 15) + (y 16 + y 17 + y 18) + y 67) % 6 = 0 := by
    have h := hnat 2; rw [exp2] at h; omega
  have E3 : (4 * y 0 + (y 1 + y 2 + y 3) + (y 6 + y 7 + y 8) +
      (y 11 + y 12 + y 13) + (y 16 + y 17 + y 18) + 5 * y 65 + 5 * y 66 +
      5 * y 67) % 6 = 0 := by
    have h := hnat 3; rw [exp3] at h; omega
  have E4 : (y 19 + (y 23 + y 24) + (y 25 + y 26 + y 27) + 5 * y 70) % 6 = 0 := by
    have h := hnat 4; rw [exp4] at h; omega
  have E5 : (y 19 + (y 28 + y 29) + (y 30 + y 31 + y 32) + y 70 + 5 * y 71) % 6 = 0 := by
    have h := hnat 5; rw [exp5] at h; omega
  have E6 : (y 19 + (y 33 + y 34) + (y 35 + y 36 + y 37) + y 71) % 6 = 0 := by
    have h := hnat 6; rw [exp6] at h; omega
  have E7 : (4 * y 19 + (y 20 + y 21 + y 22) + (y 25 + y 26 + y 27) +
      (y 30 + y 31 + y 32) + (y 35 + y 36 + y 37) + 5 * y 65 + 5 * y 70 +
      5 * y 71) % 6 = 0 := by
    have h := hnat 7; rw [exp7] at h; omega
  have E8 : (y 38 + (y 42 + y 43) + (y 44 + y 45 + y 46) + 5 * y 74) % 6 = 0 := by
    have h := hnat 8; rw [exp8] at h; omega
  have E9 : (y 38 + (y 47 + y 48) + (y 49 + y 50 + y 51) + y 74 + 5 * y 75) % 6 = 0 := by
    have h := hnat 9; rw [exp9] at h; omega
  have E10 : (y 38 + (y 52 + y 53) + (y 54 + y 55 + y 56) + y 75) % 6 = 0 := by
    have h := hnat 10; rw [exp10] at h; omega
  have E11 : (4 * y 38 + (y 39 + y 40 + y 41) + (y 44 + y 45 + y 46) +
      (y 49 + y 50 + y 51) + (y 54 + y 55 + y 56) + 5 * y 65 + 5 * y 74 +
      5 * y 75) % 6 = 0 := by
    have h := hnat 11; rw [exp11] at h; omega
  have E12 : ((y 57 + y 58 + y 59 + y 60) + 5 * y 65 + 3 * y 66 + 3 * y 67 +
      2 * y 68 + 2 * y 69) % 6 = 0 := by
    have h := hnat 12; rw [exp12] at h; omega
  have E13 : ((y 61 + y 62 + y 63 + y 64) + 5 * y 65 + 3 * y 70 + 3 * y 71 +
      2 * y 72 + 2 * y 73) % 6 = 0 := by
    have h := hnat 13; rw [exp13] at h; omega
  have E14 : (y 65 + y 66 + y 67 + y 68 + y 69 + y 70 + y 71 + y 72 + y 73 +
      y 74 + y 75) % 6 = 0 := by
    have h := hnat 14; rw [exp14] at h; omega
  have blk1 := blockLemma (y 0) (y 1 + y 2 + y 3) (y 4 + y 5) (y 9 + y 10)
    (y 14 + y 15) (y 6 + y 7 + y 8) (y 11 + y 12 + y 13) (y 16 + y 17 + y 18)
    (y 65) (y 66) (y 67) (hyb 0) hb_nf1 hb_a11 hb_a12 hb_a13 hb_b11 hb_b12
    hb_b13 (hyb 65) (hyb 66) (hyb 67) E0 E1 E2 E3
  have blk2 := blockLemma (y 19) (y 20 + y 21 + y 22) (y 23 + y 24) (y 28 + y 29)
    (y 33 + y 34) (y 25 + y 26 + y 27) (y 30 + y 31 + y 32) (y 35 + y 36 + y 37)
    (y 65) (y 70) (y 71) (hyb 19) hb_nf2 hb_a21 hb_a22 hb_a23 hb_b21 hb_b22
    hb_b23 (hyb 65) (hyb 70) (hyb 71) E4 E5 E6 E7
  have blk3 := blockLemma (y 38) (y 39 + y 40 + y 41) (y 42 + y 43) (y 47 + y 48)
    (y 52 + y 53) (y 44 + y 45 + y 46) (y 49 + y 50 + y 51) (y 54 + y 55 + y 56)
    (y 65) (y 74) (y 75) (hyb 38) hb_nf3 hb_a31 hb_a32 hb_a33 hb_b31 hb_b32
    hb_b33 (hyb 65) (hyb 74) (hyb 75) E8 E9 E10 E11
  have glob := globalLemma (y 65) (y 66) (y 67) (y 68) (y 69) (y 70) (y 71)
    (y 72) (y 73) (y 74) (y 75) (y 57 + y 58 + y 59 + y 60)
    (y 61 + y 62 + y 63 + y 64) (hyb 65) (hyb 66) (hyb 67) (hyb 68) (hyb 69)
    (hyb 70) (hyb 71) (hyb 72) (hyb 73) (hyb 74) (hyb 75) hb_F1 hb_F2
    blk1.1 blk2.1 blk3.1 E12 E13 E14
  obtain ⟨c_nz1, c_nf1, c_a11, c_a12, c_a13, c_b11, c_b12, c_b13⟩ :=
    blk1.2 ⟨glob.1, glob.2.1, glob.2.2.1⟩
  obtain ⟨c_nz2, c_nf2, c_a21, c_a22, c_a23, c_b21, c_b22, c_b23⟩ :=
    blk2.2 ⟨glob.1, glob.2.2.2.2.2.1, glob.2.2.2.2.2.2.1⟩
  obtain ⟨c_nz3, c_nf3, c_a31, c_a32, c_a33, c_b31, c_b32, c_b33⟩ :=
    blk3.2 ⟨glob.1, glob.2.2.2.2.2.2.2.2.2.1, glob.2.2.2.2.2.2.2.2.2.2.1⟩
  have hr0 := glob.1
  have hx660 := glob.2.1
  have hx670 := glob.2.2.1
  have hx680 := glob.2.2.2.1
  have hx690 := glob.2.2.2.2.1
  have hx700 := glob.2.2.2.2.2.1
  have hx710 := glob.2.2.2.2.2.2.1
  have hx720 := glob.2.2.2.2.2.2.2.1
  have hx730 := glob.2.2.2.2.2.2.2.2.1
  have hx740 := glob.2.2.2.2.2.2.2.2.2.1
  have hx750 := glob.2.2.2.2.2.2.2.2.2.2.1
  have hF10 := glob.2.2.2.2.2.2.2.2.2.2.2.1
  have hF20 := glob.2.2.2.2.2.2.2.2.2.2.2.2
  have hsumy : (∑ i, y i) = 0 := by
    clear E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 hnat hb_nf1 hb_a11 hb_b11 hb_a12 hb_b12 hb_a13 hb_b13 hb_nf2 hb_a21 hb_b21 hb_a22 hb_b22 hb_a23 hb_b23 hb_nf3 hb_a31 hb_b31 hb_a32 hb_b32 hb_a33 hb_b33 hb_F1 hb_F2 hvcast v1 v2 v3 v4 v5 exp0 exp1 exp2 exp3 exp4 exp5 exp6 exp7 exp8 exp9 exp10 exp11 exp12 exp13 exp14 blk1 blk2 blk3 glob hyb hycard hTne hsum
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨k, hk⟩ := i
    interval_cases k
    · exact c_nz1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a11).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a11).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b11).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b11).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b11).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a12).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a12).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b12).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b12).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b12).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a13).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a13).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b13).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b13).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b13).2
    · exact c_nz2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf2).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf2).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf2).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a21).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a21).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b21).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b21).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b21).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a22).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a22).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b22).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b22).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b22).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a23).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a23).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b23).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b23).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b23).2
    · exact c_nz3
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf3).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf3).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf3).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a31).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a31).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b31).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b31).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b31).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a32).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a32).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b32).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b32).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b32).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a33).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a33).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b33).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b33).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b33).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).2
    · exact (Nat.eq_zero_of_add_eq_zero hF10).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).2
    · exact (Nat.eq_zero_of_add_eq_zero hF20).2
    · exact hr0
    · exact hx660
    · exact hx670
    · exact hx680
    · exact hx690
    · exact hx700
    · exact hx710
    · exact hx720
    · exact hx730
    · exact hx740
    · exact hx750
  rw [hsumy] at hTpos
  omega

theorem zeroSumFree_castLE : ∀ {m n : Nat} (h : m ≤ n) {G : Type} [AddCommMonoid G]
    (s : Fin n → G), ZeroSumFree s →
    ZeroSumFree (fun i : Fin m => s (Fin.castLE h i)) := by
  intro m n h G _ s hs T hT
  have hinj : Function.Injective (Fin.castLE h) := by
    intro a b hab
    apply Fin.ext
    exact congrArg (fun j : Fin n => j.val) hab
  have hne : (T.image (Fin.castLE h)).Nonempty := hT.image _
  have hzero := hs (T.image (Fin.castLE h)) hne
  rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)] at hzero
  exact hzero

theorem first55_of_seqS (s : Fin 76 → (Fin 15 → ZMod 6)) (hs : ZeroSumFree s) :
    ZeroSumFree (fun i : Fin 55 => s (Fin.castLE (show 55 ≤ 76 by norm_num) i)) :=
  -- One-line specialization in situ: `first55_of_seqS seqS seqS_zeroSumFree`.
  zeroSumFree_castLE (show 55 ≤ 76 by norm_num) s hs

theorem seqS_first55_zeroSumFree :
    ZeroSumFree (fun i : Fin 55 => seqS (Fin.castLE (show 55 ≤ 76 by norm_num) i)) :=
  first55_of_seqS seqS seqS_zeroSumFree

end Ning2026AFK

theorem solution :
    ZeroSumFree (fun i : Fin 55 => seqS (Fin.castLE (show 55 ≤ 76 by norm_num) i)) :=
  Ning2026AFK.seqS_first55_zeroSumFree
