-- Prove2me | solution 1 for SimpleOmega94.compression_colony_pack
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:10:32.119017+00:00
-- url     : https://prove2.me/submissions/6aed3c7a-6f84-4758-9488-dd9be1f7f03a

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_77.hex_89.Thm_SimpleOmega94_halving_mixing
import Theorems.hex_8e.hex_09.Thm_SimpleOmega94_halving_colonies_and_bases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.CompressionColonyPack

/-! ## Section 0: Shared Definitions, Bit Splitting, Greedy Bin-Packing, Canonical Bundling -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private lemma xorVec_invol {n : ℕ} (x s : Fin n → Bool) : xorVec (xorVec x s) s = x := by
  funext i; simp [xorVec]

private lemma xorVec_zero {n : ℕ} (x : Fin n → Bool) : xorVec x (fun _ => false) = x := by
  funext i; simp [xorVec]

private def relayIdTab (K : Type) [Field K] (w : ℕ) : (Fin (2 * w) → Bool) → K := fun y =>
  if ∀ j : Fin w,
      y ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left w Nat.zero_lt_two)⟩ =
      y ⟨w + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 w) (Nat.two_mul w).symm⟩
  then 1 else 0

private def perm3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl (Fin 3),
    Equiv.swap (1 : Fin 3) 2,
    Equiv.swap (0 : Fin 3) 1,
    (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2),
    (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2),
    Equiv.swap (0 : Fin 3) 2]

private def relaySplitTab (K : Type) [Field K] (ord : Fin 6) (wL wR : ℕ) :
    (Fin (2 * (wL + wR)) → Bool) → K := fun y =>
  let bW : Fin 3 → ℕ := ![wL + wR, wL, wR]
  let off (k : Fin 3) : ℕ :=
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 ord k').1 < (perm3 ord k).1), bW k'
  if (∀ j : Fin wL,
        ∃ (h0 : off 0 + j.1 < 2 * (wL + wR)) (h1 : off 1 + j.1 < 2 * (wL + wR)),
          y ⟨off 0 + j.1, h0⟩ = y ⟨off 1 + j.1, h1⟩) ∧
     (∀ j : Fin wR,
        ∃ (h0 : off 0 + wL + j.1 < 2 * (wL + wR)) (h2 : off 2 + j.1 < 2 * (wL + wR)),
          y ⟨off 0 + wL + j.1, h0⟩ = y ⟨off 2 + j.1, h2⟩)
  then 1 else 0

private lemma relaySplitTab_zero_eq (K : Type) [Field K] (wL wR : ℕ)
    (y : Fin (2 * (wL + wR)) → Bool) :
    relaySplitTab K 0 wL wR y =
      if (∀ j : Fin wL, y ⟨j.1, by omega⟩ = y ⟨wL + wR + j.1, by omega⟩) ∧
         (∀ j : Fin wR, y ⟨wL + j.1, by omega⟩ = y ⟨wL + wR + wL + j.1, by omega⟩)
      then 1 else 0 := by
  have hoff0 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = 0 := by
    have hset : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1) = ∅ := by
      ext k'; fin_cases k' <;> simp [perm3]
    rw [hset, Finset.sum_empty]
  have hoff1 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = wL + wR := by
    have hset : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1) = {0} := by
      ext k'; fin_cases k' <;> simp [perm3]
    rw [hset, Finset.sum_singleton]; rfl
  have hoff2 : (∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1),
      (![wL + wR, wL, wR] : Fin 3 → ℕ) k') = wL + wR + wL := by
    have hset : Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1) = {0, 1} := by
      ext k'; fin_cases k' <;> simp [perm3]
    rw [hset, Finset.sum_pair (by decide)]; rfl
  dsimp only [relaySplitTab]
  congr 1; apply propext; constructor
  · rintro ⟨hL, hR⟩; constructor
    · intro j; rcases hL j with ⟨h0, h1, heq⟩
      have he0 : (⟨_, h0⟩ : Fin (2 * (wL + wR))) = ⟨j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he1 : (⟨_, h1⟩ : Fin (2 * (wL + wR))) = ⟨wL + wR + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff1])
      rw [← he0, ← he1]; exact heq
    · intro j; rcases hR j with ⟨h0, h2, heq⟩
      have he0 : (⟨_, h0⟩ : Fin (2 * (wL + wR))) = ⟨wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he2 : (⟨_, h2⟩ : Fin (2 * (wL + wR))) = ⟨wL + wR + wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff2])
      rw [← he0, ← he2]; exact heq
  · rintro ⟨hL, hR⟩; constructor
    · intro j; refine ⟨by rw [hoff0]; omega, by rw [hoff1]; omega, ?_⟩
      have he0 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + j.1, by rw [hoff0]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he1 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 1).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + j.1, by rw [hoff1]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨wL + wR + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff1])
      rw [he0, he1]; exact hL j
    · intro j; refine ⟨by rw [hoff0]; omega, by rw [hoff2]; omega, ?_⟩
      have he0 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 0).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + wL + j.1, by rw [hoff0]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff0]; omega)
      have he2 : (⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 0 k').1 < (perm3 0 2).1),
          (![wL + wR, wL, wR] : Fin 3 → ℕ) k') + j.1, by rw [hoff2]; omega⟩ : Fin (2 * (wL + wR))) =
          ⟨wL + wR + wL + j.1, by omega⟩ := Fin.ext (by dsimp only; rw [hoff2])
      rw [he0, he2]; exact hR j

private def polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
    ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)

private def polyMulBits (a b : ℕ) : ℕ :=
  polyMulLoop a b (Nat.log 2 a + 1) 0

private def polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
    let db := Nat.log 2 b
    ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)

private def polyRemBits (a b : ℕ) : ℕ :=
  if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a

private def polyMulModBits (P a b : ℕ) : ℕ :=
  polyRemBits (polyMulBits a b) P

private def isIrredPolyBits (d P : ℕ) : Bool :=
  decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
    (List.range (2 ^ (d / 2 + 1))).all
      (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))

private def irredPoly (d : ℕ) : ℕ :=
  match (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
  | some c => 2 ^ d + c
  | none => 0

private def alphaPerm (ϱ : ℕ) (α : Fin (2 ^ ϱ - 1)) (i : Fin (2 ^ ϱ)) : Fin (2 ^ ϱ) :=
  ⟨polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 % 2 ^ ϱ, Nat.mod_lt _ (Nat.two_pow_pos ϱ)⟩

private noncomputable def colIntervalLoad (H μ_hi ϱ : ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm i).1 >>> (ϱ - j) = p),
    load v g i

private noncomputable def colMarkTable (H E μ_hi ϱ : ℕ)
    (src dst : Fin E → Fin H)
    (shiftHi : Fin E → Fin (2 ^ μ_hi))
    (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (thresh : ℝ) : ℕ → ℕ → Fin H → Fin (2 ^ μ_hi) → ℕ → Bool :=
  Nat.rec
    (fun _ v g p => decide (colIntervalLoad H μ_hi ϱ αPerm load v g ϱ p > thresh))
    (fun rem prev r' v g p =>
      if r' ≤ rem then prev r' v g p
      else
        let j := ϱ - (rem + 1)
        decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
        prev rem v g (2 * p) || prev rem v g (2 * p + 1) ||
        (List.finRange E).any fun e =>
          let s := stepOf e
          if 1 ≤ s ∧ s ≤ rem + 1 then
            let g' : Fin (2 ^ μ_hi) :=
              ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
            let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
            (List.range (2 ^ s)).any fun q =>
              let p' := ((p <<< s) ^^^ q) ^^^ τs
              (decide (src e = v) && prev (rem + 1 - s) (dst e) g' p') ||
              (decide (dst e = v) && prev (rem + 1 - s) (src e) g' p')
          else false)

private noncomputable def colMark (H E μ_hi ϱ : ℕ)
    (src dst : Fin E → Fin H)
    (shiftHi : Fin E → Fin (2 ^ μ_hi))
    (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : Bool :=
  colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh ϱ (ϱ - j) v g p

private noncomputable def colDepth (H E μ_hi ϱ : ℕ)
    (src dst : Fin E → Fin H)
    (shiftHi : Fin E → Fin (2 ^ μ_hi))
    (shiftLo : Fin E → Fin (2 ^ ϱ))
    (stepOf : Fin E → ℕ)
    (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
    (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)) : ℕ :=
  ((List.range (ϱ + 1)).find? fun j =>
    !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j
      ((αPerm i).1 >>> (ϱ - j))).getD ϱ

/-! ### Bit-Vector Splitting (`(Fin μ → Bool) ≃ Fin (2 ^ (μ - ϱ)) × Fin (2 ^ ϱ)`) -/

private lemma bitsToNat_succ {B : ℕ} (a : Fin (B + 1) → Bool) :
    bitsToNat a = bitsToNat (fun i : Fin B => a i.castSucc) +
      if a (Fin.last B) then 2 ^ B else 0 := by
  unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl

private lemma testBit_add_two_pow {B n k : ℕ} (hn : n < 2 ^ B) :
    Nat.testBit (n + 2 ^ B) k = if k = B then true else Nat.testBit n k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : k < B
  · rw [if_neg (by omega)]
    have hdvd : 2 ^ k ∣ 2 ^ B := Nat.pow_dvd_pow 2 (by omega)
    have hpow : 2 ^ B / 2 ^ k = 2 ^ (B - k) := by
      rw [← Nat.pow_sub_mul_pow 2 (show k ≤ B by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
    rw [Nat.add_div_of_dvd_left hdvd, hpow]
    have hev : 2 ^ (B - k) % 2 = 0 := by
      have : B - k = (B - k - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    simp [Nat.add_mod, hev]
  · by_cases heq : k = B
    · subst heq; rw [if_pos rfl]
      have hdiv : (n + 2 ^ k) / 2 ^ k = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hn]
      simp [hdiv]
    · rw [if_neg heq]
      have hle : 2 ^ (B + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : n + 2 ^ B < 2 ^ k := by rw [pow_succ, mul_two] at hle; omega
      have h2 : n < 2 ^ k := by omega
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

private lemma testBit_bitsToNat {B : ℕ} (a : Fin B → Bool) (k : ℕ) :
    Nat.testBit (bitsToNat a) k = if hk : k < B then a ⟨k, hk⟩ else false := by
  induction B generalizing k with
  | zero => simp [bitsToNat]
  | succ B ih =>
    rw [bitsToNat_succ]
    have hlt : bitsToNat (fun i : Fin B => a i.castSucc) < 2 ^ B := bitsToNat_lt _
    by_cases hlast : a (Fin.last B)
    · rw [if_pos hlast, testBit_add_two_pow hlt, ih]
      by_cases hk : k < B
      · have hk' : k < B + 1 := by omega
        rw [if_neg (by omega), dif_pos hk, dif_pos hk']; rfl
      · by_cases hkeq : k = B
        · subst hkeq
          have hk' : k < k + 1 := by omega
          rw [if_pos rfl, dif_pos hk']
          exact hlast.symm
        · have hk' : ¬ k < B + 1 := by omega
          rw [if_neg hkeq, dif_neg hk, dif_neg hk']
    · rw [if_neg hlast, add_zero, ih]
      by_cases hk : k < B
      · have hk' : k < B + 1 := by omega
        rw [dif_pos hk, dif_pos hk']; rfl
      · by_cases hkeq : k = B
        · subst hkeq
          have hk' : k < k + 1 := by omega
          rw [dif_neg hk, dif_pos hk']
          exact (Bool.eq_false_iff.mpr hlast).symm
        · have hk' : ¬ k < B + 1 := by omega
          rw [dif_neg hk, dif_neg hk']

private lemma bitsToNat_testBit_of_lt {B n : ℕ} (hn : n < 2 ^ B) :
    bitsToNat (fun i : Fin B => Nat.testBit n i.1) = n := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_bitsToNat]
  by_cases hk : k < B
  · simp [hk]
  · rw [dif_neg hk]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))).symm

private lemma bitsToNat_xor {B : ℕ} (a b : Fin B → Bool) :
    bitsToNat (xorVec a b) = bitsToNat a ^^^ bitsToNat b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, testBit_bitsToNat, testBit_bitsToNat, testBit_bitsToNat]
  by_cases hk : k < B
  · simp [hk, xorVec]
  · simp [hk]

private def hiBits {μ ϱ : ℕ} (hϱμ : ϱ ≤ μ) (x : Fin μ → Bool) : Fin (2 ^ (μ - ϱ)) :=
  ⟨bitsToNat (fun k : Fin (μ - ϱ) => x ⟨ϱ + k.1, by omega⟩), bitsToNat_lt _⟩

private def loBits {μ ϱ : ℕ} (hϱμ : ϱ ≤ μ) (x : Fin μ → Bool) : Fin (2 ^ ϱ) :=
  ⟨bitsToNat (fun k : Fin ϱ => x ⟨k.1, by omega⟩), bitsToNat_lt _⟩

private def combineBits {μ ϱ : ℕ} (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Fin μ → Bool :=
  fun k => if _hk : k.1 < ϱ then Nat.testBit i.1 k.1 else Nat.testBit g.1 (k.1 - ϱ)

private def bitsSplitEquiv {μ ϱ : ℕ} (hϱμ : ϱ ≤ μ) :
    (Fin μ → Bool) ≃ Fin (2 ^ (μ - ϱ)) × Fin (2 ^ ϱ) where
  toFun x := (hiBits hϱμ x, loBits hϱμ x)
  invFun p := combineBits p.1 p.2
  left_inv x := by
    funext k
    dsimp only [combineBits, hiBits, loBits]
    split_ifs with hk
    · rw [testBit_bitsToNat, dif_pos hk]
    · rw [testBit_bitsToNat, dif_pos (by omega)]
      congr 1; ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨g, i⟩
    apply Prod.ext <;> apply Fin.ext
    · dsimp only [hiBits, combineBits]
      have hfn : (fun k : Fin (μ - ϱ) =>
          if _hk : ϱ + k.1 < ϱ then Nat.testBit i.1 (ϱ + k.1) else Nat.testBit g.1 (ϱ + k.1 - ϱ)) =
          (fun k : Fin (μ - ϱ) => Nat.testBit g.1 k.1) := by
        funext k; rw [dif_neg (by omega)]; congr 1; omega
      rw [hfn, bitsToNat_testBit_of_lt g.2]
    · dsimp only [loBits, combineBits]
      have hfn : (fun k : Fin ϱ =>
          if _hk : k.1 < ϱ then Nat.testBit i.1 k.1 else Nat.testBit g.1 (k.1 - ϱ)) =
          (fun k : Fin ϱ => Nat.testBit i.1 k.1) := by
        funext k; rw [dif_pos k.2]
      rw [hfn, bitsToNat_testBit_of_lt i.2]

private lemma hiBits_xor {μ ϱ : ℕ} (hϱμ : ϱ ≤ μ) (x y : Fin μ → Bool) :
    (hiBits hϱμ (xorVec x y)).1 = (hiBits hϱμ x).1 ^^^ (hiBits hϱμ y).1 := by
  dsimp only [hiBits]
  exact bitsToNat_xor (fun k : Fin (μ - ϱ) => x ⟨ϱ + k.1, by omega⟩)
    (fun k : Fin (μ - ϱ) => y ⟨ϱ + k.1, by omega⟩)

private lemma loBits_xor {μ ϱ : ℕ} (hϱμ : ϱ ≤ μ) (x y : Fin μ → Bool) :
    (loBits hϱμ (xorVec x y)).1 = (loBits hϱμ x).1 ^^^ (loBits hϱμ y).1 := by
  dsimp only [loBits]
  exact bitsToNat_xor (fun k : Fin ϱ => x ⟨k.1, by omega⟩) (fun k : Fin ϱ => y ⟨k.1, by omega⟩)

/-! ### Greedy Bin-Packing with Heavy-Item Partition -/

private def binWeight {α : Type} (w : α → ℕ) (b : List α) : ℕ :=
  (b.map w).sum

private def greedyPackLightAux {α : Type} (w : α → ℕ) (T : ℕ) :
    List α → List α → ℕ → List (List α) → List (List α)
  | [], cur, _, acc => if cur.isEmpty then acc else cur :: acc
  | x :: xs, cur, curW, acc =>
    if cur.isEmpty then greedyPackLightAux w T xs [x] (w x) acc
    else if curW + w x ≤ T then greedyPackLightAux w T xs (x :: cur) (curW + w x) acc
    else greedyPackLightAux w T xs [x] (w x) (cur :: acc)

private def greedyPackLight {α : Type} (w : α → ℕ) (T : ℕ) (xs : List α) : List (List α) :=
  greedyPackLightAux w T xs [] 0 []

private def greedyPack {α : Type} (w : α → ℕ) (T : ℕ) (xs : List α) : List (List α) :=
  let heavy := xs.filter (fun x => decide (T < w x))
  let light := xs.filter (fun x => decide (w x ≤ T))
  heavy.map (fun x => [x]) ++ greedyPackLight w T light

private lemma greedyPackLightAux_perm {α : Type} (w : α → ℕ) (T : ℕ)
    (xs cur : List α) (curW : ℕ) (acc : List (List α)) :
    (greedyPackLightAux w T xs cur curW acc).flatten.Perm (xs ++ cur ++ acc.flatten) := by
  induction xs generalizing cur curW acc with
  | nil =>
    dsimp only [greedyPackLightAux]
    cases cur with
    | nil => simp
    | cons a l => simp
  | cons x xs ih =>
    dsimp only [greedyPackLightAux]
    split_ifs with h1 h2
    · cases cur with
      | nil =>
        refine (ih [x] (w x) acc).trans ?_
        have hm := List.perm_middle (a := x) (l₁ := xs) (l₂ := acc.flatten)
        simp only [List.append_nil, List.cons_append, List.append_assoc] at hm ⊢
        exact hm
      | cons _ _ => simp at h1
    · refine (ih (x :: cur) (curW + w x) acc).trans ?_
      have hm := (List.perm_middle (a := x) (l₁ := xs) (l₂ := cur)).append_right acc.flatten
      simp only [List.append_assoc, List.cons_append] at hm ⊢
      exact hm
    · refine (ih [x] (w x) (cur :: acc)).trans ?_
      have hm := List.perm_middle (a := x) (l₁ := xs) (l₂ := cur ++ acc.flatten)
      simp only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append] at hm ⊢
      exact hm

private lemma greedyPackLightAux_props {α : Type} (w : α → ℕ) (T : ℕ)
    (xs cur : List α) (curW : ℕ) (acc : List (List α))
    (hxs : ∀ x ∈ xs, w x ≤ T)
    (hcurW : curW = binWeight w cur)
    (hcurT : binWeight w cur ≤ T)
    (hcurEmpty : cur = [] → acc = [])
    (haccNE : ∀ b ∈ acc, 1 ≤ b.length)
    (haccT : ∀ b ∈ acc, binWeight w b ≤ T)
    (haccAdj : ∀ i (hi : i + 1 < acc.length),
      T < binWeight w acc[i] + binWeight w acc[i + 1])
    (hcurAdj : ∀ (h0 : 0 < acc.length), T < binWeight w cur + binWeight w acc[0]) :
    (∀ b ∈ greedyPackLightAux w T xs cur curW acc, 1 ≤ b.length ∧ binWeight w b ≤ T) ∧
    (∀ i (hi : i + 1 < (greedyPackLightAux w T xs cur curW acc).length),
      T < binWeight w (greedyPackLightAux w T xs cur curW acc)[i] +
          binWeight w (greedyPackLightAux w T xs cur curW acc)[i + 1]) := by
  induction xs generalizing cur curW acc with
  | nil =>
    dsimp only [greedyPackLightAux]
    cases cur with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact ⟨fun b hb => ⟨haccNE b hb, haccT b hb⟩, haccAdj⟩
    | cons a l =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact ⟨by simp, hcurT⟩
        · exact ⟨haccNE b hb', haccT b hb'⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.length_cons] at hi
          exact hcurAdj (by omega)
        | succ i' =>
          simp only [List.length_cons] at hi
          exact haccAdj i' (by omega)
  | cons x xs ih =>
    have hxT : w x ≤ T := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, w y ≤ T := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    dsimp only [greedyPackLightAux]
    split_ifs with h1 h2
    · cases cur with
      | nil =>
        have hacc0 : acc = [] := hcurEmpty rfl
        subst hacc0
        exact ih [x] (w x) [] hxs' (by simp [binWeight]) (by simpa [binWeight] using hxT)
          (by simp) (by simp) (by simp) (by simp) (by simp)
      | cons _ _ => simp at h1
    · refine ih (x :: cur) (curW + w x) acc hxs'
        (by dsimp only [binWeight] at hcurW ⊢; simp only [List.map_cons, List.sum_cons]; omega)
        (by dsimp only [binWeight] at hcurW ⊢; simp only [List.map_cons, List.sum_cons]; omega)
        (by simp) haccNE haccT haccAdj (fun h0 => ?_)
      have hprev := hcurAdj h0
      simp only [binWeight, List.map_cons, List.sum_cons] at hprev ⊢
      omega
    · cases cur with
      | nil => simp at h1
      | cons a l =>
        refine ih [x] (w x) ((a :: l) :: acc) hxs'
          (by simp [binWeight]) (by simpa [binWeight] using hxT) (by simp)
          (fun b hb => by
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb'
            · simp
            · exact haccNE b hb')
          (fun b hb => by
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb'
            · exact hcurT
            · exact haccT b hb')
          (fun i hi => by
            cases i with
            | zero => simp only [List.length_cons] at hi; exact hcurAdj (by omega)
            | succ i' => simp only [List.length_cons] at hi; exact haccAdj i' (by omega))
          (fun _ => by
            simp only [List.getElem_cons_zero, binWeight, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero] at hcurW ⊢
            omega)

private lemma list_sum_ge_pair_mul {α : Type} (f : α → ℕ) (T : ℕ) (L : List α)
    (hadj : ∀ i (hi : i + 1 < L.length), T < f L[i] + f L[i + 1]) :
    (L.length / 2) * T ≤ (L.map f).sum := by
  match L with
  | [] => simp
  | [_] => simp
  | a :: b :: rest =>
    have h0 : T < f a + f b := hadj 0 (by simp)
    have hrest : ∀ i (hi : i + 1 < rest.length), T < f rest[i] + f rest[i + 1] := fun i hi =>
      hadj (i + 2) (by simp; omega)
    have ih := list_sum_ge_pair_mul f T rest hrest
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hdiv : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
    rw [hdiv, Nat.add_mul, one_mul]
    omega

private lemma list_perm_map_sum {α : Type} (f : α → ℕ) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    (l₁.map f).sum = (l₂.map f).sum :=
  (hp.map f).sum_eq

private lemma list_flatten_map_sum {α : Type} (f : α → ℕ) (L : List (List α)) :
    (L.map (binWeight f)).sum = (L.flatten.map f).sum := by
  induction L with
  | nil => simp
  | cons b bs ih => simp [binWeight, ih]

private lemma perm_filter_append_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (a := a) (l₁ := l.filter p) (l₂ := l.filter (fun x => !p x))).trans
        (List.Perm.cons a ih)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons a ih

private lemma greedyPack_props {α : Type} (w : α → ℕ) (T u_min : ℕ) (hT : 1 ≤ T) (hu : 1 ≤ u_min)
    (xs : List α) (hmin : ∀ x ∈ xs, u_min ≤ w x) :
    let bins := greedyPack w T xs
    bins.flatten.Perm xs ∧
    (∀ b ∈ bins, 1 ≤ b.length ∧ b.length ≤ T / u_min + 1) ∧
    bins.length ≤ 2 * ((xs.map w).sum / T) + 1 ∧
    (bins.map (fun b => (binWeight w b) ^ 2)).sum ≤
      (xs.map (fun x => (w x) ^ 2)).sum + T * (xs.map w).sum := by
  let heavy := xs.filter (fun x => decide (T < w x))
  let light := xs.filter (fun x => decide (w x ≤ T))
  have hpart : (heavy ++ light).Perm xs := by
    have h1 : light = xs.filter (fun x => !decide (T < w x)) := by
      dsimp only [light]; congr 1; funext x; by_cases h : T < w x
      · simp [h, show ¬ w x ≤ T by omega]
      · simp [h, show w x ≤ T by omega]
    rw [h1]
    exact perm_filter_append_not (fun x => decide (T < w x)) xs
  have hlightW : ∀ x ∈ light, w x ≤ T := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hheavyW : ∀ x ∈ heavy, T < w x := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hlightPerm : (greedyPackLight w T light).flatten.Perm light := by
    simpa [greedyPackLight] using greedyPackLightAux_perm w T light [] 0 []
  have hlightProps := greedyPackLightAux_props w T light [] 0 [] hlightW rfl (Nat.zero_le _)
    (fun _ => rfl) (by simp) (by simp) (by simp) (by simp)
  have hperm : (greedyPack w T xs).flatten.Perm xs := by
    dsimp only [greedyPack]
    rw [List.flatten_append]
    have hhf : ∀ hs : List α, (hs.map (fun x => [x])).flatten = hs := fun hs => by
      induction hs with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hhf]
    exact (List.Perm.append (List.Perm.refl heavy) hlightPerm).trans hpart
  refine ⟨hperm, ?_, ?_, ?_⟩
  · intro b hb
    dsimp only [greedyPack] at hb
    rw [List.mem_append] at hb
    rcases hb with hbH | hbL
    · rw [List.mem_map] at hbH
      rcases hbH with ⟨x, _, rfl⟩
      simp
    · rcases hlightProps.1 b hbL with ⟨hne, hleT⟩
      refine ⟨hne, ?_⟩
      have hmul : b.length * u_min ≤ binWeight w b := by
        have hsub : ∀ x ∈ b, u_min ≤ w x := fun x hx => by
          have hx1 : x ∈ (greedyPackLight w T light).flatten := List.mem_flatten.mpr ⟨b, hbL, hx⟩
          have hx2 : x ∈ light := hlightPerm.subset hx1
          exact hmin x (List.mem_filter.mp hx2).1
        clear hne hleT hbL hlightProps hlightPerm hperm hpart
        induction b with
        | nil => simp
        | cons a l ih =>
          have ha := hsub a List.mem_cons_self
          have hl := ih (fun y hy => hsub y (List.mem_cons_of_mem a hy))
          simp only [List.length_cons, Nat.add_mul, one_mul, binWeight, List.map_cons, List.sum_cons] at hl ⊢
          omega
      have hdiv : b.length ≤ T / u_min := (Nat.le_div_iff_mul_le hu).mpr (hmul.trans hleT)
      omega
  · change (heavy.map (fun x => [x]) ++ greedyPackLight w T light).length ≤ 2 * ((xs.map w).sum / T) + 1
    rw [List.length_append, List.length_map]
    have hS : (xs.map w).sum = (heavy.map w).sum + (light.map w).sum := by
      rw [← List.sum_append, ← List.map_append]
      exact (list_perm_map_sum w hpart).symm
    have hH_gen : ∀ hs : List α, (∀ x ∈ hs, T < w x) → hs.length * T ≤ (hs.map w).sum := by
      intro hs hhs
      induction hs with
      | nil => simp
      | cons a l ih =>
        have ha := hhs a List.mem_cons_self
        have hl := ih (fun y hy => hhs y (List.mem_cons_of_mem a hy))
        simp only [List.length_cons, Nat.add_mul, one_mul, List.map_cons, List.sum_cons]
        omega
    have hH : heavy.length * T ≤ (heavy.map w).sum := hH_gen heavy hheavyW
    have hL : ((greedyPackLight w T light).length / 2) * T ≤ (light.map w).sum := by
      have h1 := list_sum_ge_pair_mul (binWeight w) T (greedyPackLight w T light) hlightProps.2
      rw [list_flatten_map_sum, list_perm_map_sum w hlightPerm] at h1
      exact h1
    have htot : (heavy.length + (greedyPackLight w T light).length / 2) * T ≤ (xs.map w).sum := by
      rw [Nat.add_mul, hS]; exact Nat.add_le_add hH hL
    have hdiv : heavy.length + (greedyPackLight w T light).length / 2 ≤ (xs.map w).sum / T :=
      (Nat.le_div_iff_mul_le hT).mpr htot
    omega
  · change ((heavy.map (fun x => [x]) ++ greedyPackLight w T light).map (fun b => (binWeight w b) ^ 2)).sum ≤
      (xs.map (fun x => (w x) ^ 2)).sum + T * (xs.map w).sum
    rw [List.map_append, List.sum_append, List.map_map]
    have hHsq : (heavy.map ((fun b => (binWeight w b) ^ 2) ∘ fun x => [x])).sum =
        (heavy.map (fun x => (w x) ^ 2)).sum :=
      congrArg List.sum (List.map_congr_left fun x _ => by simp [binWeight])
    have hLsq : ((greedyPackLight w T light).map (fun b => (binWeight w b) ^ 2)).sum ≤
        T * (light.map w).sum := by
      have h1 : ∀ bs : List (List α), (∀ b ∈ bs, binWeight w b ≤ T) →
          (bs.map (fun b => (binWeight w b) ^ 2)).sum ≤ T * (bs.map (binWeight w)).sum := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b rest ih =>
          have hb := hbs b List.mem_cons_self
          have hr := ih (fun c hc => hbs c (List.mem_cons_of_mem b hc))
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          have hsq : (binWeight w b) ^ 2 ≤ T * binWeight w b := by
            rw [sq]; exact Nat.mul_le_mul_right _ hb
          omega
      have h2 := h1 (greedyPackLight w T light) (fun b hb => (hlightProps.1 b hb).2)
      rwa [list_flatten_map_sum, list_perm_map_sum w hlightPerm] at h2
    have hSsq : (heavy.map (fun x => (w x) ^ 2)).sum ≤ (xs.map (fun x => (w x) ^ 2)).sum := by
      rw [← list_perm_map_sum (fun x => (w x) ^ 2) hpart, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    have hSl : (light.map w).sum ≤ (xs.map w).sum := by
      rw [← list_perm_map_sum w hpart, List.map_append, List.sum_append]
      exact Nat.le_add_left _ _
    rw [hHsq]
    have hmul : T * (light.map w).sum ≤ T * (xs.map w).sum := Nat.mul_le_mul_left T hSl
    omega

/-! ### Canonical `(col, locIdx, j)` Bundling for Any Loopless Adjacent-Hosted Edge Graph -/

private lemma canonicalBundle_of_edgeGraph
    (numHost numCols locCap nExt numVerts numIntEdges : ℕ)
    (adj : Fin numHost → Fin numHost → Bool)
    (hSym : ∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁)
    (col : Fin numHost → Fin numCols)
    (hDist2 : ∀ h₁ h₂, h₁ ≠ h₂ →
      (adj h₁ h₂ = true ∨ ∃ h₀, adj h₁ h₀ = true ∧ adj h₀ h₂ = true) →
      col h₁ ≠ col h₂)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin locCap)
    (hInjLoc : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (extDeg : Fin numVerts → ℕ)
    (extWire : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (hExtInj : ∀ v₁ p₁ v₂ p₂, extWire v₁ p₁ = extWire v₂ p₂ →
      (⟨v₁, p₁⟩ : Σ v, Fin (extDeg v)) = ⟨v₂, p₂⟩)
    (ep1 ep2 : Fin numIntEdges → Fin numVerts)
    (hNoLoop : ∀ e, ep1 e ≠ ep2 e)
    (hAdjEdge : ∀ e, hostOf (ep1 e) = hostOf (ep2 e) ∨
      adj (hostOf (ep1 e)) (hostOf (ep2 e)) = true) :
    ∃ (deg : Fin numVerts → ℕ)
      (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
      (inBundleW : Fin numVerts → Fin numVerts → ℕ)
      (portEdge : ∀ v : Fin numVerts,
        Fin (deg v) ≃ Fin (extDeg v) ⊕ { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v }),
      (∀ e : Fin numIntEdges,
        (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e).card ≤ 2) ∧
      (∀ e : Fin numIntEdges,
        1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e).card) ∧
      (∀ b : Fin nExt,
        (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inr b).card ≤ 1) ∧
      (∀ u v, inBundleW u v = inBundleW v u) ∧
      (∀ u, inBundleW u u = 0) ∧
      (∀ u v, 0 < inBundleW u v →
        hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
      (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
      (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
      (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
        ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
          pv.1 = extDeg v +
            (∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * locCap + (locIdx u').1 <
              (col (hostOf u)).1 * locCap + (locIdx u).1),
              inBundleW v u') + j ∧
          pu.1 = extDeg u +
            (∑ v' ∈ Finset.univ.filter (fun v' =>
              (col (hostOf v')).1 * locCap + (locIdx v').1 <
              (col (hostOf v)).1 * locCap + (locIdx v).1),
              inBundleW u v') + j ∧
          wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
      (∀ v₁ p₁ v₂ p₂ e,
        wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
        hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
      (∀ v q, wire v ((portEdge v).symm (Sum.inl q)) = Sum.inr (extWire v q)) ∧
      (∀ v (e : Fin numIntEdges) (he : ep1 e = v ∨ ep2 e = v),
        wire v ((portEdge v).symm (Sum.inr ⟨e, he⟩)) = Sum.inl e) := by
  let edgeSet (v u : Fin numVerts) : Finset (Fin numIntEdges) :=
    Finset.univ.filter fun e => (ep1 e = v ∧ ep2 e = u) ∨ (ep1 e = u ∧ ep2 e = v)
  have hedgeSet_symm : ∀ v u, edgeSet v u = edgeSet u v := fun v u => by
    ext e; simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact or_comm
  have hedgeSet_diag : ∀ v, edgeSet v v = ∅ := fun v => by
    ext e; simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hNoLoop e (h1.trans h2.symm)
  let inBundleW (v u : Fin numVerts) : ℕ := (edgeSet v u).card
  have hinBW_symm : ∀ v u, inBundleW v u = inBundleW u v := fun v u =>
    congrArg Finset.card (hedgeSet_symm v u)
  have hinBW_diag : ∀ v, inBundleW v v = 0 := fun v => by
    dsimp only [inBundleW]; rw [hedgeSet_diag]; rfl
  have hinBW_adj : ∀ v u, 0 < inBundleW v u →
      hostOf v = hostOf u ∨ adj (hostOf v) (hostOf u) = true := by
    intro v u hpos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hAdjEdge e
    · rcases hAdjEdge e with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr (by rw [hSym]; exact hadj)
  let key (u : Fin numVerts) : ℕ := (col (hostOf u)).1 * locCap + (locIdx u).1
  have hKeyInj : ∀ v u₁ u₂, 0 < inBundleW v u₁ → 0 < inBundleW v u₂ → key u₁ = key u₂ → u₁ = u₂ := by
    intro v u₁ u₂ h1 h2 hkeq
    by_contra hne
    have hloc1 := (locIdx u₁).2
    have hloc2 := (locIdx u₂).2
    have hcol_eq : col (hostOf u₁) = col (hostOf u₂) := by
      apply Fin.ext
      have hdiv1 : key u₁ / locCap = (col (hostOf u₁)).1 := by
        dsimp only [key]
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < locCap), Nat.div_eq_of_lt hloc1, add_zero]
      have hdiv2 : key u₂ / locCap = (col (hostOf u₂)).1 := by
        dsimp only [key]
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < locCap), Nat.div_eq_of_lt hloc2, add_zero]
      rw [← hdiv1, ← hdiv2, hkeq]
    have hhost_eq : hostOf u₁ = hostOf u₂ := by
      by_contra hneH
      have ha1 := hinBW_adj v u₁ h1
      have ha2 := hinBW_adj v u₂ h2
      have hreach : adj (hostOf u₁) (hostOf u₂) = true ∨
          ∃ h₀, adj (hostOf u₁) h₀ = true ∧ adj h₀ (hostOf u₂) = true := by
        rcases ha1 with heq1 | hadj1
        · rcases ha2 with heq2 | hadj2
          · exact absurd (heq1.symm.trans heq2) hneH
          · exact Or.inl (heq1 ▸ hadj2)
        · rcases ha2 with heq2 | hadj2
          · exact Or.inl (by rw [← heq2, hSym]; exact hadj1)
          · exact Or.inr ⟨hostOf v, by rw [hSym]; exact hadj1, hadj2⟩
      exact hDist2 (hostOf u₁) (hostOf u₂) hneH hreach hcol_eq
    have hloc_eq : locIdx u₁ = locIdx u₂ := by
      apply Fin.ext
      dsimp only [key] at hkeq
      rw [hhost_eq] at hkeq
      omega
    exact hne (hInjLoc u₁ u₂ hhost_eq hloc_eq)
  let deg (v : Fin numVerts) : ℕ := extDeg v + ∑ u : Fin numVerts, inBundleW v u
  let offset (v u : Fin numVerts) : ℕ :=
    extDeg v + ∑ u' ∈ Finset.univ.filter (fun u' => key u' < key u), inBundleW v u'
  have hoff_lt : ∀ v u (j : Fin (inBundleW v u)), offset v u + j.1 < deg v := by
    intro v u j
    let s := Finset.univ.filter (fun u' : Fin numVerts => key u' < key u)
    have hu_not : u ∉ s := by simp [s]
    have hsub : insert u s ⊆ Finset.univ := Finset.subset_univ _
    have hle : inBundleW v u + ∑ u' ∈ s, inBundleW v u' ≤ ∑ u' : Fin numVerts, inBundleW v u' := by
      rw [← Finset.sum_insert hu_not]
      exact Finset.sum_le_sum_of_subset hsub
    have hj := j.2
    dsimp only [offset, deg, s] at hle ⊢
    omega
  let portFun (v : Fin numVerts) :
      Fin (extDeg v) ⊕ (Σ u : Fin numVerts, Fin (inBundleW v u)) → Fin (deg v)
    | Sum.inl q => ⟨q.1, by dsimp [deg]; omega⟩
    | Sum.inr ⟨u, j⟩ => ⟨offset v u + j.1, hoff_lt v u j⟩
  have hPortInj : ∀ v, Function.Injective (portFun v) := by
    intro v a b hab
    have hval : (portFun v a).1 = (portFun v b).1 := congrArg Fin.val hab
    rcases a with q₁ | ⟨u₁, j₁⟩ <;> rcases b with q₂ | ⟨u₂, j₂⟩
    · exact congrArg Sum.inl (Fin.ext hval)
    · dsimp [portFun, offset] at hval; have := q₁.2; omega
    · dsimp [portFun, offset] at hval; have := q₂.2; omega
    · dsimp [portFun] at hval
      have hpos1 : 0 < inBundleW v u₁ := Nat.zero_lt_of_lt j₁.2
      have hpos2 : 0 < inBundleW v u₂ := Nat.zero_lt_of_lt j₂.2
      by_cases hu : u₁ = u₂
      · subst hu
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval))))
      · exfalso
        have hk_ne : key u₁ ≠ key u₂ := fun h => hu (hKeyInj v u₁ u₂ hpos1 hpos2 h)
        have hstep : ∀ a b : Fin numVerts, key a < key b →
            offset v a + inBundleW v a ≤ offset v b := by
          intro a b hlt
          let sa := Finset.univ.filter (fun u' : Fin numVerts => key u' < key a)
          let sb := Finset.univ.filter (fun u' : Fin numVerts => key u' < key b)
          have ha_not : a ∉ sa := by simp [sa]
          have hsub : insert a sa ⊆ sb := by
            intro x hx
            simp only [Finset.mem_insert, sa, sb, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx' <;> omega
          have hle := Finset.sum_le_sum_of_subset (f := fun u' => inBundleW v u') hsub
          rw [Finset.sum_insert ha_not] at hle
          dsimp only [offset, sa, sb] at hle ⊢; omega
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have := hstep u₁ u₂ hlt; have := j₁.2; omega
        · have := hstep u₂ u₁ hgt; have := j₂.2; omega
  let portSplit (v : Fin numVerts) :
      Fin (extDeg v) ⊕ (Σ u : Fin numVerts, Fin (inBundleW v u)) ≃ Fin (deg v) :=
    Equiv.ofBijective (portFun v) ((Fintype.bijective_iff_injective_and_card (portFun v)).mpr
      ⟨hPortInj v, by simp [deg]⟩)
  let edgeAt (v u : Fin numVerts) (j : Fin (inBundleW v u)) : Fin numIntEdges :=
    ((edgeSet v u).orderIsoOfFin rfl j).1
  have hedgeAt_mem : ∀ v u j, edgeAt v u j ∈ edgeSet v u := fun v u j =>
    ((edgeSet v u).orderIsoOfFin rfl j).2
  have hedgeAt_symm : ∀ (v u : Fin numVerts) (j : ℕ) (h1 : j < inBundleW v u) (h2 : j < inBundleW u v),
      edgeAt v u ⟨j, h1⟩ = edgeAt u v ⟨j, h2⟩ := by
    intro v u j h1 h2
    have hset : edgeSet v u = edgeSet u v := hedgeSet_symm v u
    dsimp only [edgeAt]
    have heq : ∀ (s₁ s₂ : Finset (Fin numIntEdges)) (hs : s₁ = s₂) (h1' : j < s₁.card) (h2' : j < s₂.card),
        (s₁.orderIsoOfFin rfl ⟨j, h1'⟩).1 = (s₂.orderIsoOfFin rfl ⟨j, h2'⟩).1 := by
      rintro s₁ _ rfl _ _; rfl
    exact heq (edgeSet v u) (edgeSet u v) hset h1 h2
  let incToEdge (v : Fin numVerts) :
      (Σ u : Fin numVerts, Fin (inBundleW v u)) → { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } :=
    fun ⟨u, j⟩ =>
      ⟨edgeAt v u j, by
        have hm := hedgeAt_mem v u j
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2⟩
  let edgeToInc (v : Fin numVerts) :
      { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } → (Σ u : Fin numVerts, Fin (inBundleW v u)) :=
    fun ⟨e, he⟩ =>
      let u : Fin numVerts := if ep1 e = v then ep2 e else ep1 e
      have hmem : e ∈ edgeSet v u := by
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, u]
        by_cases h1 : ep1 e = v
        · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
        · rw [if_neg h1]; exact Or.inr ⟨rfl, he.resolve_left h1⟩
      ⟨u, ((edgeSet v u).orderIsoOfFin rfl).symm ⟨e, hmem⟩⟩
  let incEquiv (v : Fin numVerts) :
      (Σ u : Fin numVerts, Fin (inBundleW v u)) ≃ { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } :=
    { toFun := incToEdge v
      invFun := edgeToInc v
      left_inv := fun ⟨u, j⟩ => by
        dsimp only [incToEdge, edgeToInc]
        have hm := hedgeAt_mem v u j
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hu : (if ep1 (edgeAt v u j) = v then ep2 (edgeAt v u j) else ep1 (edgeAt v u j)) = u := by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1]; exact h2
          · rw [if_neg (fun h => hNoLoop _ (h.trans h2.symm))]; exact h1
        refine Sigma.ext hu ?_
        have hheq : ∀ (u' : Fin numVerts) (hu' : u' = u) (hm' : edgeAt v u j ∈ edgeSet v u'),
            HEq (((edgeSet v u').orderIsoOfFin rfl).symm ⟨edgeAt v u j, hm'⟩) j := by
          intro u' hu' hm'; subst hu'
          exact heq_of_eq (by
            have : (⟨edgeAt v u' j, hm'⟩ : edgeSet v u') = (edgeSet v u').orderIsoOfFin rfl j :=
              Subtype.ext rfl
            rw [this]; exact ((edgeSet v u').orderIsoOfFin rfl).symm_apply_apply j)
        exact hheq _ hu _
      right_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        dsimp only [incToEdge, edgeToInc, edgeAt]
        exact congrArg Subtype.val (((edgeSet v _).orderIsoOfFin rfl).apply_symm_apply _) }
  let portEdge (v : Fin numVerts) :
      Fin (deg v) ≃ Fin (extDeg v) ⊕ { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } :=
    (portSplit v).symm.trans (Equiv.sumCongr (Equiv.refl _) (incEquiv v))
  let wire (v : Fin numVerts) (p : Fin (deg v)) : Fin numIntEdges ⊕ Fin nExt :=
    match portEdge v p with
    | Sum.inl q => Sum.inr (extWire v q)
    | Sum.inr ⟨e, _⟩ => Sum.inl e
  have hwire_ext : ∀ v q, wire v ((portEdge v).symm (Sum.inl q)) = Sum.inr (extWire v q) := by
    intro v q; dsimp only [wire]; rw [(portEdge v).apply_symm_apply]
  have hwire_int : ∀ v (e : Fin numIntEdges) (he : ep1 e = v ∨ ep2 e = v),
      wire v ((portEdge v).symm (Sum.inr ⟨e, he⟩)) = Sum.inl e := by
    intro v e he; dsimp only [wire]; rw [(portEdge v).apply_symm_apply]
  have hwire_split_inr : ∀ v u j, wire v (portSplit v (Sum.inr ⟨u, j⟩)) = Sum.inl (edgeAt v u j) := by
    intro v u j
    dsimp only [wire, portEdge]
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  refine ⟨deg, wire, inBundleW, portEdge, ?_, ?_, ?_, hinBW_symm, hinBW_diag, hinBW_adj,
    fun _ => rfl, ?_, ?_, ?_, hwire_ext, hwire_int⟩
  · intro e
    let vp1 : Σ v : Fin numVerts, Fin (deg v) := ⟨ep1 e, (portEdge (ep1 e)).symm (Sum.inr ⟨e, Or.inl rfl⟩)⟩
    let vp2 : Σ v : Fin numVerts, Fin (deg v) := ⟨ep2 e, (portEdge (ep2 e)).symm (Sum.inr ⟨e, Or.inr rfl⟩)⟩
    have hsub : (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e) ⊆
        {vp1, vp2} := by
      rintro ⟨v, p⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      dsimp only [wire] at hv
      cases hpe : portEdge v p with
      | inl q => rw [hpe] at hv; cases hv
      | inr eh =>
        rw [hpe] at hv
        injection hv with heq
        obtain ⟨e', he'⟩ := eh
        dsimp only at heq; subst heq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases he' with rfl | rfl
        · left; refine Sigma.ext rfl (heq_of_eq ?_)
          exact (portEdge (ep1 e')).injective (by rw [hpe, (portEdge _).apply_symm_apply])
        · right; refine Sigma.ext rfl (heq_of_eq ?_)
          exact (portEdge (ep2 e')).injective (by rw [hpe, (portEdge _).apply_symm_apply])
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · intro e
    let vp1 : Σ v : Fin numVerts, Fin (deg v) := ⟨ep1 e, (portEdge (ep1 e)).symm (Sum.inr ⟨e, Or.inl rfl⟩)⟩
    have hmem : vp1 ∈ Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwire_int (ep1 e) e (Or.inl rfl)⟩
    exact Finset.card_pos.mpr ⟨vp1, hmem⟩
  · intro b
    refine Finset.card_le_one.mpr ?_
    rintro ⟨v₁, p₁⟩ h1 ⟨v₂, p₂⟩ h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only [wire] at h1 h2
    cases hpe1 : portEdge v₁ p₁ with
    | inr _ => rw [hpe1] at h1; cases h1
    | inl q₁ =>
      cases hpe2 : portEdge v₂ p₂ with
      | inr _ => rw [hpe2] at h2; cases h2
      | inl q₂ =>
        rw [hpe1] at h1; rw [hpe2] at h2
        injection h1 with hb1; injection h2 with hb2
        have hq := hExtInj v₁ q₁ v₂ q₂ (hb1.trans hb2.symm)
        have hv : v₁ = v₂ := congrArg Sigma.fst hq
        subst hv
        have hq' : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp hq).2
        subst hq'
        exact Sigma.ext rfl (heq_of_eq ((portEdge v₁).injective (hpe1.trans hpe2.symm)))
  · intro v p
    constructor
    · intro hlt
      have hpe : portEdge v p = Sum.inl ⟨p.1, hlt⟩ := by
        have hsp : portSplit v (Sum.inl ⟨p.1, hlt⟩) = p := Fin.ext rfl
        dsimp only [portEdge]; conv_lhs => rw [← hsp]
        rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      refine ⟨extWire v ⟨p.1, hlt⟩, ?_⟩
      dsimp only [wire]; rw [hpe]
    · rintro ⟨b, hb⟩
      dsimp only [wire] at hb
      cases hpe : portEdge v p with
      | inr _ => rw [hpe] at hb; cases hb
      | inl q =>
        have hsp : (portSplit v).symm p = Sum.inl q := by
          dsimp only [portEdge] at hpe
          cases h' : (portSplit v).symm p with
          | inl q' =>
            rw [Equiv.trans_apply, h'] at hpe
            injection hpe with hqq
            exact congrArg Sum.inl hqq
          | inr _ => rw [Equiv.trans_apply, h'] at hpe; cases hpe
        have hp : p = portSplit v (Sum.inl q) := ((portSplit v).symm_apply_eq).mp hsp
        rw [hp]; exact q.2
  · intro v u j hj
    have hj' : j < inBundleW u v := by rw [hinBW_symm]; exact hj
    refine ⟨edgeAt v u ⟨j, hj⟩, portSplit v (Sum.inr ⟨u, ⟨j, hj⟩⟩),
      portSplit u (Sum.inr ⟨v, ⟨j, hj'⟩⟩), rfl, rfl, hwire_split_inr v u ⟨j, hj⟩, ?_⟩
    rw [hwire_split_inr u v ⟨j, hj'⟩, hedgeAt_symm v u j hj hj']
  · intro v₁ p₁ v₂ p₂ e h1 h2
    have hmem : ∀ v p, wire v p = Sum.inl e → v = ep1 e ∨ v = ep2 e := by
      intro v p hp; dsimp only [wire] at hp
      cases hpe : portEdge v p with
      | inl _ => rw [hpe] at hp; cases hp
      | inr eh =>
        rw [hpe] at hp; injection hp with heq; subst heq
        exact eh.2.imp Eq.symm Eq.symm
    rcases hmem v₁ p₁ h1 with rfl | rfl <;> rcases hmem v₂ p₂ h2 with rfl | rfl
    · exact Or.inl rfl
    · exact hAdjEdge e
    · rcases hAdjEdge e with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [hSym]; exact h)
    · exact Or.inl rfl

/-! ## Section 2a: Colony Marking, Good `α` Existence, and Colony Host Graph -/

private lemma shiftRight_xor (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma shiftRight_shiftRight (a j k : ℕ) : (a >>> j) >>> k = a >>> (j + k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftRight]; congr 1; omega

private lemma eq_shiftLeft_add_mod (a s : ℕ) : ((a >>> s) <<< s) + (a % 2 ^ s) = a := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, mul_comm, Nat.div_add_mod]

private lemma shiftRight_lt_two_pow {a m k : ℕ} (ha : a < 2 ^ m) (hkm : k ≤ m) :
    a >>> k < 2 ^ (m - k) := by
  rw [Nat.shiftRight_eq_div_pow]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel hkm]
  exact ha

private lemma shiftLeft_shiftRight_cancel (a s : ℕ) : (a <<< s) >>> s = a := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel a (Nat.two_pow_pos s)

private structure ColonyPackData where
  g_0 : ℕ
  D : ℕ
  hg0 : 1 ≤ g_0
  hD : 1 ≤ D
  H : ℕ
  E_host : ℕ
  E : ℕ
  μ : ℕ
  ϱ : ℕ
  nExt : ℕ
  L : ℕ
  T : ℕ
  u_min : ℕ
  hϱ1 : 1 ≤ ϱ
  hϱμ : ϱ ≤ μ
  hL : 1 ≤ L
  hT : 1 ≤ T
  hu1 : 1 ≤ u_min
  huT : u_min ≤ T
  srcH : Fin E_host → Fin H
  dstH : Fin E_host → Fin H
  shiftH : Fin E_host → (Fin μ → Bool)
  hNoLoopH : ∀ eh, srcH eh ≠ dstH eh
  hDegH : ∀ h : Fin H,
    (Finset.univ.filter fun eh => srcH eh = h).card +
    (Finset.univ.filter fun eh => dstH eh = h).card ≤ g_0
  numSlots : Fin H → ℕ
  hSlotsPos : ∀ h, 1 ≤ numSlots h
  extDeg : ∀ h : Fin H, Fin (numSlots h) → (Fin μ → Bool) → ℕ
  extWire : ∀ h s x, Fin (extDeg h s x) → Fin nExt
  hExtInj : ∀ h₁ s₁ x₁ p₁ h₂ s₂ x₂ p₂,
    extWire h₁ s₁ x₁ p₁ = extWire h₂ s₂ x₂ p₂ →
    (⟨h₁, s₁, x₁, p₁⟩ :
      Σ (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool), Fin (extDeg h s x)) =
    ⟨h₂, s₂, x₂, p₂⟩
  hExtSingle : ∀ h s x, 0 < extDeg h s x → numSlots h = 1
  src : Fin E → Σ h : Fin H, Fin (numSlots h)
  dst : Fin E → Σ h : Fin H, Fin (numSlots h)
  shift : Fin E → (Fin μ → Bool)
  width : Fin E → (Fin μ → Bool) → ℕ
  hEdgeHost : ∀ e, ∃ eh : Fin E_host,
    (((src e).1 = srcH eh ∧ (dst e).1 = dstH eh) ∨
     ((src e).1 = dstH eh ∧ (dst e).1 = srcH eh)) ∧
    shift e = shiftH eh
  hMinInt : ∀ h s x,
    ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
     (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e)))) = 0 ∨
    u_min ≤ ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
     (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e))))
  hRowLoad : ∀ h x,
    (∑ s : Fin (numSlots h),
      (extDeg h s x +
        ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
         (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e)))))) ≤ D * T
  hExtBound : ∀ h s x, 2 * extDeg h s x ≤ T
  hTotLoad : (∑ h : Fin H, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool,
    if 0 < ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e))))
    then extDeg h s x +
         ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e))))
    else 0) ≤ L
  hSqLoad : (∑ h : Fin H, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool,
    if 0 < ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e))))
    then (extDeg h s x +
         ((∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e))))) ^ 2
    else 0) ≤ L * T
  hExtSize : 48 * D * nExt ≤ L
  hHostSize : 4 * H * 2 ^ (μ - ϱ) * D * T ≤ L

namespace ColonyPackData

variable (C : ColonyPackData)

private abbrev g_1 : ℕ := C.g_0 + 1
private abbrev stepVal : ℕ := 64 * Nat.clog 2 (2 * C.g_1)
private abbrev g_col : ℕ := C.g_1 * 2 ^ C.stepVal + C.g_1
private abbrev W : ℕ := 36 * C.L
private abbrev M_bin : ℕ := C.T / C.u_min + 1
private abbrev InOcc : Type := Σ (h : Fin C.H), Fin (C.numSlots h) × (Fin C.μ → Bool)

private def intDeg (h : Fin C.H) (s : Fin (C.numSlots h)) (x : Fin C.μ → Bool) : ℕ :=
  (∑ e ∈ Finset.univ.filter (fun e => C.src e = ⟨h, s⟩), C.width e x) +
  (∑ e ∈ Finset.univ.filter (fun e => C.dst e = ⟨h, s⟩), C.width e (xorVec x (C.shift e)))

private def fullDeg (h : Fin C.H) (s : Fin (C.numSlots h)) (x : Fin C.μ → Bool) : ℕ :=
  C.extDeg h s x + C.intDeg h s x

private def srcExt (e : Fin (C.E_host + C.H)) : Fin (2 * C.H) :=
  if he : e.1 < C.E_host then ⟨(C.srcH ⟨e.1, he⟩).1, by omega⟩
  else ⟨e.1 - C.E_host, by omega⟩

private def dstExt (e : Fin (C.E_host + C.H)) : Fin (2 * C.H) :=
  if he : e.1 < C.E_host then ⟨(C.dstH ⟨e.1, he⟩).1, by omega⟩
  else ⟨C.H + (e.1 - C.E_host), by omega⟩

private def shiftExtHi (e : Fin (C.E_host + C.H)) : Fin (2 ^ (C.μ - C.ϱ)) :=
  if he : e.1 < C.E_host then hiBits C.hϱμ (C.shiftH ⟨e.1, he⟩) else ⟨0, Nat.two_pow_pos _⟩

private def shiftExtLo (e : Fin (C.E_host + C.H)) : Fin (2 ^ C.ϱ) :=
  if he : e.1 < C.E_host then loBits C.hϱμ (C.shiftH ⟨e.1, he⟩) else ⟨0, Nat.two_pow_pos _⟩

private def stepExt (_ : Fin (C.E_host + C.H)) : ℕ := C.stepVal

private def loadExt (v : Fin (2 * C.H)) (g : Fin (2 ^ (C.μ - C.ϱ))) (i : Fin (2 ^ C.ϱ)) : ℝ :=
  let bx := combineBits g i
  if hv : v.1 < C.H then
    ((∑ s : Fin (C.numSlots ⟨v.1, hv⟩),
      if 0 < C.intDeg ⟨v.1, hv⟩ s bx then C.fullDeg ⟨v.1, hv⟩ s bx else 0 : ℕ) : ℝ)
  else
    ((C.D * ∑ s : Fin (C.numSlots ⟨v.1 - C.H, by omega⟩),
      if 0 < C.intDeg ⟨v.1 - C.H, by omega⟩ s bx then
        2 * C.extDeg ⟨v.1 - C.H, by omega⟩ s bx
      else 0 : ℕ) : ℝ)

private noncomputable def totalMarked (α : Fin (2 ^ C.ϱ - 1)) : ℕ :=
  ∑ v : Fin (2 * C.H), ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ j : Fin (C.ϱ + 1),
    ∑ p : Fin (2 ^ j.1),
      cond (colMark (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt C.shiftExtHi
        C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt (24 * ((C.D * C.T : ℕ) : ℝ))
        v g j.1 p.1) 1 0

private lemma degExt_le (v : Fin (2 * C.H)) :
    (Finset.univ.filter fun e => C.srcExt e = v).card +
    (Finset.univ.filter fun e => C.dstExt e = v).card ≤ C.g_1 := by
  by_cases hv : v.1 < C.H
  · let h : Fin C.H := ⟨v.1, hv⟩
    have hsrc : (Finset.univ.filter fun e : Fin (C.E_host + C.H) => C.srcExt e = v).card ≤
        (Finset.univ.filter fun eh : Fin C.E_host => C.srcH eh = h).card + 1 := by
      let S1 := Finset.univ.filter fun e : Fin (C.E_host + C.H) => e.1 < C.E_host ∧ C.srcExt e = v
      let S2 := Finset.univ.filter fun e : Fin (C.E_host + C.H) => ¬ e.1 < C.E_host ∧ C.srcExt e = v
      have hsub : (Finset.univ.filter fun e : Fin (C.E_host + C.H) => C.srcExt e = v) ⊆ S1 ∪ S2 := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2] at he ⊢
        by_cases hlt : e.1 < C.E_host
        · exact Or.inl ⟨hlt, he⟩
        · exact Or.inr ⟨hlt, he⟩
      have h1 : S1.card ≤ (Finset.univ.filter fun eh : Fin C.E_host => C.srcH eh = h).card := by
        by_cases hE : 0 < C.E_host
        · refine Finset.card_le_card_of_injOn
            (fun e => if he : e.1 < C.E_host then ⟨e.1, he⟩ else ⟨0, hE⟩) ?_ ?_
          · intro e he
            simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases he with ⟨hlt, hse⟩
            simp only [dif_pos hlt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [srcExt] at hse; rw [dif_pos hlt] at hse
            exact Fin.ext (by simpa [h] using congrArg Fin.val hse)
          · intro e₁ he₁ e₂ he₂ heq
            simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
            dsimp only at heq
            rw [dif_pos he₁.1, dif_pos he₂.1] at heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
        · have hS10 : S1 = ∅ := by
            ext e; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]; omega
          rw [hS10, Finset.card_empty]; exact Nat.zero_le _
      have h2 : S2.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro e₁ he₁ e₂ he₂
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have hse1 := he₁.2; have hse2 := he₂.2
        dsimp only [srcExt] at hse1 hse2
        rw [dif_neg he₁.1] at hse1; rw [dif_neg he₂.1] at hse2
        have hv1 : e₁.1 - C.E_host = v.1 := congrArg Fin.val hse1
        have hv2 : e₂.1 - C.E_host = v.1 := congrArg Fin.val hse2
        exact Fin.ext (by omega)
      calc (Finset.univ.filter fun e => C.srcExt e = v).card
          ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add h1 h2
    have hdst : (Finset.univ.filter fun e : Fin (C.E_host + C.H) => C.dstExt e = v).card ≤
        (Finset.univ.filter fun eh : Fin C.E_host => C.dstH eh = h).card := by
      by_cases hE : 0 < C.E_host
      · refine Finset.card_le_card_of_injOn
          (fun e => if he : e.1 < C.E_host then ⟨e.1, he⟩ else ⟨0, hE⟩) ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hlt : e.1 < C.E_host := by
            by_contra hge
            dsimp only [dstExt] at he; rw [dif_neg hge] at he
            have := congrArg Fin.val he; dsimp only at this; omega
          rw [dif_pos hlt]
          dsimp only [dstExt] at he; rw [dif_pos hlt] at he
          exact Fin.ext (by simpa [h] using congrArg Fin.val he)
        · intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          have hlt1 : e₁.1 < C.E_host := by
            by_contra hge; dsimp only [dstExt] at he₁; rw [dif_neg hge] at he₁
            have := congrArg Fin.val he₁; dsimp only at this; omega
          have hlt2 : e₂.1 < C.E_host := by
            by_contra hge; dsimp only [dstExt] at he₂; rw [dif_neg hge] at he₂
            have := congrArg Fin.val he₂; dsimp only at this; omega
          dsimp only at heq
          rw [dif_pos hlt1, dif_pos hlt2] at heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
      · have h0 : (Finset.univ.filter fun e : Fin (C.E_host + C.H) => C.dstExt e = v) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro he; dsimp only [dstExt] at he; rw [dif_neg (by omega)] at he
          have := congrArg Fin.val he; dsimp only at this; omega
        rw [h0, Finset.card_empty]; exact Nat.zero_le _
    have hdeg := C.hDegH h
    dsimp only [g_1]; omega
  · have hsrc0 : (Finset.univ.filter fun e : Fin (C.E_host + C.H) => C.srcExt e = v) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro he; dsimp only [srcExt] at he
      split_ifs at he with hlt
      · have := (C.srcH ⟨e.1, hlt⟩).2; have := congrArg Fin.val he; dsimp only at this; omega
      · have := e.2; have := congrArg Fin.val he; dsimp only at this; omega
    have hdst1 : (Finset.univ.filter fun e : Fin (C.E_host + C.H) => C.dstExt e = v).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro e₁ he₁ e₂ he₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      have hge1 : ¬ e₁.1 < C.E_host := by
        intro hlt; dsimp only [dstExt] at he₁; rw [dif_pos hlt] at he₁
        have := (C.dstH ⟨e₁.1, hlt⟩).2; have := congrArg Fin.val he₁; dsimp only at this; omega
      have hge2 : ¬ e₂.1 < C.E_host := by
        intro hlt; dsimp only [dstExt] at he₂; rw [dif_pos hlt] at he₂
        have := (C.dstH ⟨e₂.1, hlt⟩).2; have := congrArg Fin.val he₂; dsimp only at this; omega
      dsimp only [dstExt] at he₁ he₂; rw [dif_neg hge1] at he₁; rw [dif_neg hge2] at he₂
      have hv1 := congrArg Fin.val he₁; have hv2 := congrArg Fin.val he₂
      dsimp only at hv1 hv2
      exact Fin.ext (by omega)
    rw [hsrc0, Finset.card_empty, zero_add]
    have := C.hg0; dsimp only [g_1]; omega

private lemma loadExt_bounds (v : Fin (2 * C.H)) (g : Fin (2 ^ (C.μ - C.ϱ))) (i : Fin (2 ^ C.ϱ)) :
    0 ≤ C.loadExt v g i ∧ C.loadExt v g i ≤ ((C.D * C.T : ℕ) : ℝ) := by
  dsimp only [loadExt]
  split_ifs with hv
  · refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
    calc (∑ s : Fin (C.numSlots ⟨v.1, hv⟩),
            if 0 < C.intDeg ⟨v.1, hv⟩ s (combineBits g i)
            then C.fullDeg ⟨v.1, hv⟩ s (combineBits g i) else 0)
        ≤ ∑ s : Fin (C.numSlots ⟨v.1, hv⟩), C.fullDeg ⟨v.1, hv⟩ s (combineBits g i) :=
          Finset.sum_le_sum fun s _ => by split_ifs <;> omega
      _ ≤ C.D * C.T := C.hRowLoad ⟨v.1, hv⟩ (combineBits g i)
  · refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
    let h : Fin C.H := ⟨v.1 - C.H, by omega⟩
    let bx := combineBits g i
    suffices hsum : (∑ s : Fin (C.numSlots h),
        if 0 < C.intDeg h s bx then 2 * C.extDeg h s bx else 0) ≤ C.T by
      exact Nat.mul_le_mul_left C.D hsum
    by_cases hex : ∃ s₀ : Fin (C.numSlots h), 0 < C.extDeg h s₀ bx
    · rcases hex with ⟨s₀, hs₀⟩
      have h1 : C.numSlots h = 1 := C.hExtSingle h s₀ bx hs₀
      have huniq : Finset.univ = ({s₀} : Finset (Fin (C.numSlots h))) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := s.2; have := s₀.2; omega)
      rw [huniq, Finset.sum_singleton]
      split_ifs
      · exact C.hExtBound h s₀ bx
      · omega
    · push Not at hex
      have hz : (∑ s : Fin (C.numSlots h),
          if 0 < C.intDeg h s bx then 2 * C.extDeg h s bx else 0) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have h0 : C.extDeg h s bx = 0 := Nat.eq_zero_of_le_zero (hex s)
          rw [h0]; simp
      rw [hz]; exact Nat.zero_le _

private lemma sum_extDeg_le :
    (∑ h : Fin C.H, ∑ s : Fin (C.numSlots h), ∑ x : Fin C.μ → Bool, C.extDeg h s x) ≤ C.nExt := by
  let P := Σ (h : Fin C.H) (s : Fin (C.numSlots h)) (x : Fin C.μ → Bool), Fin (C.extDeg h s x)
  have hinj : Function.Injective (fun p : P => C.extWire p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    rintro ⟨h₁, s₁, x₁, p₁⟩ ⟨h₂, s₂, x₂, p₂⟩ heq
    exact C.hExtInj h₁ s₁ x₁ p₁ h₂ s₂ x₂ p₂ heq
  have hcard : Fintype.card P ≤ Fintype.card (Fin C.nExt) := Fintype.card_le_of_injective _ hinj
  simpa [P, Fintype.card_sigma, Fintype.card_fin] using hcard

private lemma sum_loadExt_le :
    (∑ v : Fin (2 * C.H), ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ), C.loadExt v g i) ≤
      2 * (C.L : ℝ) := by
  let eH : Fin (2 * C.H) ≃ Fin C.H ⊕ Fin C.H :=
    { toFun := fun v => if hv : v.1 < C.H then Sum.inl ⟨v.1, hv⟩ else Sum.inr ⟨v.1 - C.H, by omega⟩
      invFun := fun s => match s with
        | Sum.inl h => ⟨h.1, by omega⟩
        | Sum.inr h => ⟨C.H + h.1, by omega⟩
      left_inv := fun v => by
        dsimp only
        split_ifs with hv
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp only; omega)
      right_inv := fun s => by
        rcases s with h | h <;> dsimp only
        · rw [dif_pos h.2]
        · rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; omega }
  rw [Fintype.sum_equiv eH _
    (fun s => ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ), C.loadExt (eH.symm s) g i)
    (fun v => by rw [eH.symm_apply_apply])]
  rw [Fintype.sum_sum_type]
  have hL1 : (∑ h : Fin C.H, ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ),
      C.loadExt (eH.symm (Sum.inl h)) g i) ≤ (C.L : ℝ) := by
    have hrew : ∀ h : Fin C.H,
        (∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ),
          C.loadExt (eH.symm (Sum.inl h)) g i) =
        ((∑ s : Fin (C.numSlots h), ∑ x : Fin C.μ → Bool,
          if 0 < C.intDeg h s x then C.fullDeg h s x else 0 : ℕ) : ℝ) := by
      intro h
      rw [← Fintype.sum_prod_type']
      rw [Fintype.sum_equiv (bitsSplitEquiv C.hϱμ).symm _
        (fun x => ((∑ s : Fin (C.numSlots h),
          if 0 < C.intDeg h s x then C.fullDeg h s x else 0 : ℕ) : ℝ))]
      · push_cast; rw [Finset.sum_comm]
      · rintro ⟨g, i⟩
        have heL : eH.symm (Sum.inl h) = ⟨h.1, by omega⟩ := rfl
        rw [heL]
        dsimp only [loadExt, bitsSplitEquiv, Equiv.coe_fn_symm_mk]
        rw [dif_pos h.2]; rfl
    simp_rw [hrew, ← Nat.cast_sum]
    exact Nat.cast_le.mpr C.hTotLoad
  have hL2 : (∑ h : Fin C.H, ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ),
      C.loadExt (eH.symm (Sum.inr h)) g i) ≤ (C.L : ℝ) := by
    have hrew : ∀ h : Fin C.H,
        (∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ),
          C.loadExt (eH.symm (Sum.inr h)) g i) =
        ((C.D * ∑ s : Fin (C.numSlots h), ∑ x : Fin C.μ → Bool,
          if 0 < C.intDeg h s x then 2 * C.extDeg h s x else 0 : ℕ) : ℝ) := by
      intro h
      rw [← Fintype.sum_prod_type']
      rw [Fintype.sum_equiv (bitsSplitEquiv C.hϱμ).symm _
        (fun x => ((C.D * ∑ s : Fin (C.numSlots h),
          if 0 < C.intDeg h s x then 2 * C.extDeg h s x else 0 : ℕ) : ℝ))]
      · push_cast; rw [← Finset.mul_sum, Finset.sum_comm]
      · rintro ⟨g, i⟩
        have heR : eH.symm (Sum.inr h) = ⟨C.H + h.1, by omega⟩ := rfl
        have hcb : (bitsSplitEquiv C.hϱμ).symm (g, i) = combineBits g i := rfl
        rw [heR, hcb]
        dsimp only [loadExt]
        rw [dif_neg (by omega)]
        have hfin : (⟨C.H + h.1 - C.H, by omega⟩ : Fin C.H) = h := Fin.ext (by dsimp only; omega)
        rw [hfin]
    simp_rw [hrew, ← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    calc (∑ h : Fin C.H, C.D * ∑ s : Fin (C.numSlots h), ∑ x : Fin C.μ → Bool,
            if 0 < C.intDeg h s x then 2 * C.extDeg h s x else 0)
        = 2 * C.D * ∑ h : Fin C.H, ∑ s : Fin (C.numSlots h), ∑ x : Fin C.μ → Bool,
            if 0 < C.intDeg h s x then C.extDeg h s x else 0 := by
          rw [← Finset.mul_sum, show 2 * C.D = C.D * 2 by ring, mul_assoc]
          congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
          split_ifs <;> ring
      _ ≤ 2 * C.D * ∑ h : Fin C.H, ∑ s : Fin (C.numSlots h), ∑ x : Fin C.μ → Bool,
            C.extDeg h s x := by
          apply Nat.mul_le_mul_left
          exact Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ =>
            Finset.sum_le_sum fun x _ => by split_ifs <;> omega
      _ ≤ 2 * C.D * C.nExt := Nat.mul_le_mul_left _ C.sum_extDeg_le
      _ ≤ 48 * C.D * C.nExt := by
          have : 2 * C.D ≤ 48 * C.D := Nat.mul_le_mul_right C.D (by omega)
          exact Nat.mul_le_mul_right C.nExt this
      _ ≤ C.L := C.hExtSize
  linarith

private noncomputable def alphaEquiv (α : Fin (2 ^ C.ϱ - 1)) : Equiv.Perm (Fin (2 ^ C.ϱ)) :=
  Equiv.ofBijective (alphaPerm C.ϱ α) ((halving_mixing.2.1 C.ϱ C.hϱ1).2.2.1 α)

private lemma alphaEquiv_apply (α : Fin (2 ^ C.ϱ - 1)) (i : Fin (2 ^ C.ϱ)) :
    C.alphaEquiv α i = alphaPerm C.ϱ α i := rfl

private lemma alphaEquiv_xor (α : Fin (2 ^ C.ϱ - 1)) (i₁ i₂ : Fin (2 ^ C.ϱ)) :
    (C.alphaEquiv α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
      (C.alphaEquiv α i₁).1 ^^^ (C.alphaEquiv α i₂).1 := by
  have hm := halving_mixing.2.1 C.ϱ C.hϱ1
  have hlt1 : polyMulModBits (irredPoly C.ϱ) (α.1 + 1) i₁.1 < 2 ^ C.ϱ := hm.1 α i₁
  have hlt2 : polyMulModBits (irredPoly C.ϱ) (α.1 + 1) i₂.1 < 2 ^ C.ϱ := hm.1 α i₂
  have hlt12 : polyMulModBits (irredPoly C.ϱ) (α.1 + 1) (i₁.1 ^^^ i₂.1) < 2 ^ C.ϱ :=
    hm.1 α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩
  rw [C.alphaEquiv_apply, C.alphaEquiv_apply, C.alphaEquiv_apply]
  dsimp only [alphaPerm]
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt12]
  exact hm.2.1 α i₁ i₂

private lemma colony_marking_summary :
    (∀ α v g i,
      let j := colDepth (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt
        C.shiftExtHi C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt
        (24 * ((C.D * C.T : ℕ) : ℝ)) v g i
      j ≤ C.ϱ ∧
      colMark (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt
        C.shiftExtHi C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt
        (24 * ((C.D * C.T : ℕ) : ℝ)) v g j ((alphaPerm C.ϱ α i).1 >>> (C.ϱ - j)) = false ∧
      colIntervalLoad (2 * C.H) (C.μ - C.ϱ) C.ϱ (alphaPerm C.ϱ α) C.loadExt v g j
        ((alphaPerm C.ϱ α i).1 >>> (C.ϱ - j)) ≤ 24 * ((C.D * C.T : ℕ) : ℝ) ∧
      ∀ j' < j,
        colMark (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt
          C.shiftExtHi C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt
          (24 * ((C.D * C.T : ℕ) : ℝ)) v g j' ((alphaPerm C.ϱ α i).1 >>> (C.ϱ - j')) = true) ∧
    (∀ α e g i,
      let g' : Fin (2 ^ (C.μ - C.ϱ)) :=
        ⟨g.1 ^^^ (C.shiftExtHi e).1, Nat.xor_lt_two_pow g.2 (C.shiftExtHi e).2⟩
      let i' : Fin (2 ^ C.ϱ) :=
        ⟨i.1 ^^^ (C.shiftExtLo e).1, Nat.xor_lt_two_pow i.2 (C.shiftExtLo e).2⟩
      let j₁ := colDepth (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt
        C.shiftExtHi C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt
        (24 * ((C.D * C.T : ℕ) : ℝ)) (C.srcExt e) g i
      let j₂ := colDepth (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt
        C.shiftExtHi C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt
        (24 * ((C.D * C.T : ℕ) : ℝ)) (C.dstExt e) g' i'
      j₁ ≤ j₂ + C.stepVal ∧ j₂ ≤ j₁ + C.stepVal) ∧
    (∀ α,
      (∑ v : Fin (2 * C.H), ∑ g : Fin (2 ^ (C.μ - C.ϱ)),
        (Finset.univ.image fun i : Fin (2 ^ C.ϱ) =>
          let j := colDepth (2 * C.H) (C.E_host + C.H) (C.μ - C.ϱ) C.ϱ C.srcExt C.dstExt
            C.shiftExtHi C.shiftExtLo C.stepExt (alphaPerm C.ϱ α) C.loadExt
            (24 * ((C.D * C.T : ℕ) : ℝ)) v g i
          (j, (alphaPerm C.ϱ α i).1 >>> (C.ϱ - j))).card) ≤
        2 * C.H * 2 ^ (C.μ - C.ϱ) + C.totalMarked α) ∧
    (∑ α : Fin (2 ^ C.ϱ - 1), (C.totalMarked α : ℝ)) / ((2 ^ C.ϱ - 1 : ℕ) : ℝ) ≤
      (12 / (24 * ((C.D * C.T : ℕ) : ℝ))) *
        ∑ v : Fin (2 * C.H), ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ),
          C.loadExt v g i := by
  have hm := halving_mixing.2.1 C.ϱ C.hϱ1
  have hcol := halving_colonies_and_bases.2.2.2.2.1
    (H := 2 * C.H) (E := C.E_host + C.H) (μ := C.μ) (ϱ := C.ϱ) (Δ := C.g_1) (D_full := C.g_1)
    C.hϱ1 C.hϱμ (by dsimp [g_1]; omega) (le_refl _)
    C.srcExt C.dstExt (fun _ => false) C.shiftExtHi C.shiftExtLo C.loadExt
    ((C.D * C.T : ℕ) : ℝ) 24
    (Nat.cast_pos.mpr (Nat.mul_pos (by have := C.hD; omega) (by have := C.hT; omega)))
    (by norm_num)
    C.loadExt_bounds
    (fun v => by simpa using C.degExt_le v)
    C.degExt_le
    C.alphaEquiv
    C.alphaEquiv_xor
    (fun j hj i₁ i₂ hne => by
      have hcoll := hm.2.2.2 j hj i₁ i₂ hne
      have hlt : ∀ (α : Fin (2 ^ C.ϱ - 1)) (i : Fin (2 ^ C.ϱ)),
          polyMulModBits (irredPoly C.ϱ) (α.1 + 1) i.1 < 2 ^ C.ϱ := hm.1
      have hfilt : (Finset.univ.filter fun α : Fin (2 ^ C.ϱ - 1) =>
            (C.alphaEquiv α i₁).1 >>> (C.ϱ - j) = (C.alphaEquiv α i₂).1 >>> (C.ϱ - j)) =
          (Finset.univ.filter fun α : Fin (2 ^ C.ϱ - 1) =>
            polyMulModBits (irredPoly C.ϱ) (α.1 + 1) i₁.1 >>> (C.ϱ - j) =
            polyMulModBits (irredPoly C.ϱ) (α.1 + 1) i₂.1 >>> (C.ϱ - j)) := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [C.alphaEquiv_apply, C.alphaEquiv_apply]
        dsimp only [alphaPerm]
        rw [Nat.mod_eq_of_lt (hlt α i₁), Nat.mod_eq_of_lt (hlt α i₂)]
      rw [hfilt]; exact hcoll)
  exact hcol

private lemma exists_good_alpha :
    ∃ α : Fin (2 ^ C.ϱ - 1), C.totalMarked α ≤ C.L / (C.D * C.T) := by
  have hsum := C.colony_marking_summary.2.2.2
  have hM := C.sum_loadExt_le
  have hDT_pos : (0 : ℝ) < ((C.D * C.T : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by have := C.hD; omega) (by have := C.hT; omega))
  have hcard_pos : 0 < 2 ^ C.ϱ - 1 := by
    have hpow : 2 ≤ 2 ^ C.ϱ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ C.ϱ := Nat.pow_le_pow_right (by omega) C.hϱ1
    omega
  have hcard_posR : (0 : ℝ) < ((2 ^ C.ϱ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hcard_pos
  have havg : (∑ α : Fin (2 ^ C.ϱ - 1), (C.totalMarked α : ℝ)) / ((2 ^ C.ϱ - 1 : ℕ) : ℝ) ≤
      (C.L : ℝ) / ((C.D * C.T : ℕ) : ℝ) := by
    calc (∑ α : Fin (2 ^ C.ϱ - 1), (C.totalMarked α : ℝ)) / ((2 ^ C.ϱ - 1 : ℕ) : ℝ)
        ≤ (12 / (24 * ((C.D * C.T : ℕ) : ℝ))) *
            ∑ v : Fin (2 * C.H), ∑ g : Fin (2 ^ (C.μ - C.ϱ)), ∑ i : Fin (2 ^ C.ϱ),
              C.loadExt v g i := hsum
      _ ≤ (12 / (24 * ((C.D * C.T : ℕ) : ℝ))) * (2 * (C.L : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hM
          positivity
      _ = (C.L : ℝ) / ((C.D * C.T : ℕ) : ℝ) := by field_simp; ring
  have hdiv_lt : (C.L : ℝ) / ((C.D * C.T : ℕ) : ℝ) < ((C.L / (C.D * C.T) + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hDT_pos]
    have hnat : C.L < (C.L / (C.D * C.T) + 1) * (C.D * C.T) := by
      have hDT_posN : 0 < C.D * C.T := Nat.mul_pos (by have := C.hD; omega) (by have := C.hT; omega)
      have hdm := Nat.div_add_mod C.L (C.D * C.T)
      have hml := Nat.mod_lt C.L hDT_posN
      nlinarith
    exact_mod_cast hnat
  by_contra hnone
  push Not at hnone
  have hge : ∀ α : Fin (2 ^ C.ϱ - 1),
      ((C.L / (C.D * C.T) + 1 : ℕ) : ℝ) ≤ (C.totalMarked α : ℝ) := fun α =>
    Nat.cast_le.mpr (hnone α)
  have hsum_ge : ((2 ^ C.ϱ - 1 : ℕ) : ℝ) * ((C.L / (C.D * C.T) + 1 : ℕ) : ℝ) ≤
      ∑ α : Fin (2 ^ C.ϱ - 1), (C.totalMarked α : ℝ) := by
    calc ((2 ^ C.ϱ - 1 : ℕ) : ℝ) * ((C.L / (C.D * C.T) + 1 : ℕ) : ℝ)
        = ∑ _α : Fin (2 ^ C.ϱ - 1), ((C.L / (C.D * C.T) + 1 : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ α : Fin (2 ^ C.ϱ - 1), (C.totalMarked α : ℝ) :=
          Finset.sum_le_sum fun α _ => hge α
  have havg_ge : ((C.L / (C.D * C.T) + 1 : ℕ) : ℝ) ≤
      (∑ α : Fin (2 ^ C.ϱ - 1), (C.totalMarked α : ℝ)) / ((2 ^ C.ϱ - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hcard_posR, mul_comm]; exact hsum_ge
  linarith

end ColonyPackData

private structure GoodAlphaData where
  C : ColonyPackData
  α : Fin (2 ^ C.ϱ - 1)
  hGood : C.totalMarked α ≤ C.L / (C.D * C.T)

namespace GoodAlphaData

variable (G : GoodAlphaData)

private noncomputable def colDep (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i : Fin (2 ^ G.C.ϱ)) : ℕ :=
  colDepth (2 * G.C.H) (G.C.E_host + G.C.H) (G.C.μ - G.C.ϱ) G.C.ϱ G.C.srcExt G.C.dstExt
    G.C.shiftExtHi G.C.shiftExtLo G.C.stepExt (alphaPerm G.C.ϱ G.α) G.C.loadExt
    (24 * ((G.C.D * G.C.T : ℕ) : ℝ)) v g i

private noncomputable def colPref (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i : Fin (2 ^ G.C.ϱ)) : ℕ :=
  (alphaPerm G.C.ϱ G.α i).1 >>> (G.C.ϱ - G.colDep v g i)

private noncomputable def colKeyOf (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i : Fin (2 ^ G.C.ϱ)) : Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) × ℕ × ℕ :=
  (v, g, G.colDep v g i, G.colPref v g i)

private noncomputable def colSet :
    Finset (Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) × ℕ × ℕ) :=
  Finset.univ.image fun p : Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) × Fin (2 ^ G.C.ϱ) =>
    G.colKeyOf p.1 p.2.1 p.2.2

private noncomputable def numHost : ℕ := G.colSet.card

private noncomputable def hostColEquiv :
    Fin G.numHost ≃ { k // k ∈ G.colSet } :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe G.colSet)).symm

private noncomputable def hostColKey :
    Fin G.numHost ↪ Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) × ℕ × ℕ :=
  ⟨fun u => (G.hostColEquiv u).1,
   fun _ _ h => G.hostColEquiv.injective (Subtype.ext h)⟩

private noncomputable def colIdxOf (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i : Fin (2 ^ G.C.ϱ)) : Fin G.numHost :=
  G.hostColEquiv.symm ⟨G.colKeyOf v g i,
    Finset.mem_image.mpr ⟨(v, g, i), Finset.mem_univ _, rfl⟩⟩

private lemma hostColKey_colIdxOf (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i : Fin (2 ^ G.C.ϱ)) :
    G.hostColKey (G.colIdxOf v g i) = G.colKeyOf v g i := by
  dsimp only [hostColKey, colIdxOf]
  exact congrArg Subtype.val (G.hostColEquiv.apply_symm_apply _)

private lemma mem_range_hostColKey (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i : Fin (2 ^ G.C.ϱ)) :
    G.colKeyOf v g i ∈ Set.range G.hostColKey :=
  ⟨G.colIdxOf v g i, G.hostColKey_colIdxOf v g i⟩

private lemma hostColKey_spec (u : Fin G.numHost) :
    ∃ v g i, G.hostColKey u = G.colKeyOf v g i := by
  have hm := (G.hostColEquiv u).2
  dsimp only [colSet] at hm
  rw [Finset.mem_image] at hm
  rcases hm with ⟨⟨v, g, i⟩, _, heq⟩
  exact ⟨v, g, i, heq.symm⟩

private lemma numHost_le : G.numHost ≤ G.C.W / (G.C.D * G.C.T) := by
  have hcard : G.numHost ≤
      ∑ v : Fin (2 * G.C.H), ∑ g : Fin (2 ^ (G.C.μ - G.C.ϱ)),
        (Finset.univ.image fun i : Fin (2 ^ G.C.ϱ) => (G.colDep v g i, G.colPref v g i)).card := by
    let B : Finset (Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) × ℕ × ℕ) :=
      Finset.univ.biUnion fun vg : Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) =>
        (Finset.univ.image fun i : Fin (2 ^ G.C.ϱ) => (G.colDep vg.1 vg.2 i, G.colPref vg.1 vg.2 i)).image
          (fun jp => (vg.1, vg.2, jp))
    have hsub : G.colSet ⊆ B := by
      intro k hk
      rw [colSet, Finset.mem_image] at hk
      rcases hk with ⟨⟨v, g, i⟩, _, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨(v, g), Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
      exact ⟨(G.colDep v g i, G.colPref v g i),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
    calc G.numHost = G.colSet.card := rfl
      _ ≤ B.card := Finset.card_le_card hsub
      _ ≤ ∑ vg : Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)),
            ((Finset.univ.image fun i : Fin (2 ^ G.C.ϱ) =>
              (G.colDep vg.1 vg.2 i, G.colPref vg.1 vg.2 i)).image
                (fun jp => (vg.1, vg.2, jp))).card := Finset.card_biUnion_le
      _ ≤ ∑ vg : Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)),
            (Finset.univ.image fun i : Fin (2 ^ G.C.ϱ) =>
              (G.colDep vg.1 vg.2 i, G.colPref vg.1 vg.2 i)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ v : Fin (2 * G.C.H), ∑ g : Fin (2 ^ (G.C.μ - G.C.ϱ)),
            (Finset.univ.image fun i : Fin (2 ^ G.C.ϱ) =>
              (G.colDep v g i, G.colPref v g i)).card := Fintype.sum_prod_type _
  have hcc : (∑ v : Fin (2 * G.C.H), ∑ g : Fin (2 ^ (G.C.μ - G.C.ϱ)),
        (Finset.univ.image fun i : Fin (2 ^ G.C.ϱ) => (G.colDep v g i, G.colPref v g i)).card) ≤
      2 * G.C.H * 2 ^ (G.C.μ - G.C.ϱ) + G.C.totalMarked G.α :=
    G.C.colony_marking_summary.2.2.1 G.α
  have hDT_pos : 0 < G.C.D * G.C.T :=
    Nat.mul_pos (by have := G.C.hD; omega) (by have := G.C.hT; omega)
  have h1 : 2 * G.C.H * 2 ^ (G.C.μ - G.C.ϱ) ≤ G.C.L / (G.C.D * G.C.T) := by
    rw [Nat.le_div_iff_mul_le hDT_pos]
    have hH := G.C.hHostSize
    nlinarith
  have h2 : G.numHost ≤ 2 * (G.C.L / (G.C.D * G.C.T)) := by
    have hG := G.hGood
    omega
  have h3 : 2 * (G.C.L / (G.C.D * G.C.T)) ≤ (36 * G.C.L) / (G.C.D * G.C.T) := by
    rw [Nat.le_div_iff_mul_le hDT_pos]
    have hdm : (G.C.L / (G.C.D * G.C.T)) * (G.C.D * G.C.T) ≤ G.C.L := Nat.div_mul_le_self _ _
    nlinarith
  exact le_trans h2 h3

private noncomputable def adj (u₁ u₂ : Fin G.numHost) : Bool :=
  decide (u₁ ≠ u₂ ∧ ∃ (e : Fin (G.C.E_host + G.C.H)) (g₁ : Fin (2 ^ (G.C.μ - G.C.ϱ)))
      (i₁ : Fin (2 ^ G.C.ϱ)),
    let g₂ : Fin (2 ^ (G.C.μ - G.C.ϱ)) :=
      ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩
    let i₂ : Fin (2 ^ G.C.ϱ) :=
      ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩
    (G.hostColKey u₁ = G.colKeyOf (G.C.srcExt e) g₁ i₁ ∧
     G.hostColKey u₂ = G.colKeyOf (G.C.dstExt e) g₂ i₂) ∨
    (G.hostColKey u₁ = G.colKeyOf (G.C.dstExt e) g₁ i₁ ∧
     G.hostColKey u₂ = G.colKeyOf (G.C.srcExt e) g₂ i₂))

private lemma adj_iff (u₁ u₂ : Fin G.numHost) :
    G.adj u₁ u₂ = true ↔
      u₁ ≠ u₂ ∧ ∃ (e : Fin (G.C.E_host + G.C.H)) (g₁ : Fin (2 ^ (G.C.μ - G.C.ϱ)))
          (i₁ : Fin (2 ^ G.C.ϱ)),
        let g₂ : Fin (2 ^ (G.C.μ - G.C.ϱ)) :=
          ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩
        let i₂ : Fin (2 ^ G.C.ϱ) :=
          ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩
        (G.hostColKey u₁ = G.colKeyOf (G.C.srcExt e) g₁ i₁ ∧
         G.hostColKey u₂ = G.colKeyOf (G.C.dstExt e) g₂ i₂) ∨
        (G.hostColKey u₁ = G.colKeyOf (G.C.dstExt e) g₁ i₁ ∧
         G.hostColKey u₂ = G.colKeyOf (G.C.srcExt e) g₂ i₂) := by
  dsimp only [adj]; exact decide_eq_true_iff

private lemma adj_irrefl (u : Fin G.numHost) : G.adj u u = false := by
  rw [Bool.eq_false_iff]; intro h; exact ((G.adj_iff u u).mp h).1 rfl

private lemma adj_symm (u₁ u₂ : Fin G.numHost) : G.adj u₁ u₂ = G.adj u₂ u₁ := by
  apply Bool.eq_iff_iff.mpr
  rw [G.adj_iff, G.adj_iff]
  have hdir : ∀ a b,
      (a ≠ b ∧ ∃ (e : Fin (G.C.E_host + G.C.H)) (g₁ : Fin (2 ^ (G.C.μ - G.C.ϱ)))
          (i₁ : Fin (2 ^ G.C.ϱ)),
        let g₂ : Fin (2 ^ (G.C.μ - G.C.ϱ)) :=
          ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩
        let i₂ : Fin (2 ^ G.C.ϱ) :=
          ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩
        (G.hostColKey a = G.colKeyOf (G.C.srcExt e) g₁ i₁ ∧
         G.hostColKey b = G.colKeyOf (G.C.dstExt e) g₂ i₂) ∨
        (G.hostColKey a = G.colKeyOf (G.C.dstExt e) g₁ i₁ ∧
         G.hostColKey b = G.colKeyOf (G.C.srcExt e) g₂ i₂)) →
      (b ≠ a ∧ ∃ (e : Fin (G.C.E_host + G.C.H)) (g₁ : Fin (2 ^ (G.C.μ - G.C.ϱ)))
          (i₁ : Fin (2 ^ G.C.ϱ)),
        let g₂ : Fin (2 ^ (G.C.μ - G.C.ϱ)) :=
          ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩
        let i₂ : Fin (2 ^ G.C.ϱ) :=
          ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩
        (G.hostColKey b = G.colKeyOf (G.C.srcExt e) g₁ i₁ ∧
         G.hostColKey a = G.colKeyOf (G.C.dstExt e) g₂ i₂) ∨
        (G.hostColKey b = G.colKeyOf (G.C.dstExt e) g₁ i₁ ∧
         G.hostColKey a = G.colKeyOf (G.C.srcExt e) g₂ i₂)) := by
    rintro a b ⟨hne, e, g₁, i₁, hcase⟩
    refine ⟨hne.symm, e,
      ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩,
      ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩, ?_⟩
    have hgback : (⟨(g₁.1 ^^^ (G.C.shiftExtHi e).1) ^^^ (G.C.shiftExtHi e).1,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2) (G.C.shiftExtHi e).2⟩ :
        Fin (2 ^ (G.C.μ - G.C.ϱ))) = g₁ := Fin.ext (by simp)
    have hiback : (⟨(i₁.1 ^^^ (G.C.shiftExtLo e).1) ^^^ (G.C.shiftExtLo e).1,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2) (G.C.shiftExtLo e).2⟩ :
        Fin (2 ^ G.C.ϱ)) = i₁ := Fin.ext (by simp)
    dsimp only; rw [hgback, hiback]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  exact ⟨hdir u₁ u₂, hdir u₂ u₁⟩

private lemma colDep_eq_of_top_eq (v : Fin (2 * G.C.H)) (g : Fin (2 ^ (G.C.μ - G.C.ϱ)))
    (i₁ i₂ : Fin (2 ^ G.C.ϱ)) (k : ℕ) (hk : k ≤ G.C.ϱ) (hdep : G.colDep v g i₁ ≤ k)
    (htop : (alphaPerm G.C.ϱ G.α i₁).1 >>> (G.C.ϱ - k) =
            (alphaPerm G.C.ϱ G.α i₂).1 >>> (G.C.ϱ - k)) :
    G.colDep v g i₁ = G.colDep v g i₂ ∧ G.colPref v g i₁ = G.colPref v g i₂ := by
  have hprefix_eq : ∀ j ≤ k,
      (alphaPerm G.C.ϱ G.α i₁).1 >>> (G.C.ϱ - j) =
      (alphaPerm G.C.ϱ G.α i₂).1 >>> (G.C.ϱ - j) := by
    intro j hj
    have hsplit : G.C.ϱ - j = (G.C.ϱ - k) + (k - j) := by omega
    rw [hsplit, ← shiftRight_shiftRight, ← shiftRight_shiftRight, htop]
  have hsum1 := G.C.colony_marking_summary.1 G.α v g i₁
  have hsum2 := G.C.colony_marking_summary.1 G.α v g i₂
  have hle21 : G.colDep v g i₂ ≤ G.colDep v g i₁ := by
    by_contra hgt
    have hlt : G.colDep v g i₁ < G.colDep v g i₂ := Nat.lt_of_not_ge hgt
    have hm2 := hsum2.2.2.2 (G.colDep v g i₁) hlt
    rw [← hprefix_eq (G.colDep v g i₁) hdep] at hm2
    have hm1 := hsum1.2.1
    change colMark _ _ _ _ _ _ _ _ _ _ _ _ v g (G.colDep v g i₁)
      ((alphaPerm G.C.ϱ G.α i₁).1 >>> (G.C.ϱ - G.colDep v g i₁)) = false at hm1
    rw [hm1] at hm2; cases hm2
  have hle12 : G.colDep v g i₁ ≤ G.colDep v g i₂ := by
    by_contra hgt
    have hlt : G.colDep v g i₂ < G.colDep v g i₁ := Nat.lt_of_not_ge hgt
    have hm1 := hsum1.2.2.2 (G.colDep v g i₂) hlt
    rw [hprefix_eq (G.colDep v g i₂) (le_trans (le_of_lt hlt) hdep)] at hm1
    have hm2 := hsum2.2.1
    change colMark _ _ _ _ _ _ _ _ _ _ _ _ v g (G.colDep v g i₂)
      ((alphaPerm G.C.ϱ G.α i₂).1 >>> (G.C.ϱ - G.colDep v g i₂)) = false at hm2
    rw [hm2] at hm1; cases hm1
  have hdeq : G.colDep v g i₁ = G.colDep v g i₂ := le_antisymm hle12 hle21
  refine ⟨hdeq, ?_⟩
  dsimp only [colPref]; rw [← hdeq]
  exact hprefix_eq (G.colDep v g i₁) hdep

private lemma adj_deg_le (u₁ : Fin G.numHost) :
    (Finset.univ.filter fun u₂ => G.adj u₁ u₂ = true).card ≤ G.C.g_col := by
  rcases G.hostColKey_spec u₁ with ⟨v₁, g₁, i₀, hkey1⟩
  let j₁ : ℕ := G.colDep v₁ g₁ i₀
  let p₁ : ℕ := G.colPref v₁ g₁ i₀
  let s : ℕ := G.C.stepVal
  let k : ℕ := min (j₁ + s) G.C.ϱ
  have hj₁_le : j₁ ≤ G.C.ϱ := (G.C.colony_marking_summary.1 G.α v₁ g₁ i₀).1
  have hk_le : k ≤ G.C.ϱ := min_le_right _ _
  have hj₁_le_k : j₁ ≤ k := le_min (Nat.le_add_right _ _) hj₁_le
  let incEdges := Finset.univ.filter (fun e : Fin (G.C.E_host + G.C.H) =>
    G.C.srcExt e = v₁ ∨ G.C.dstExt e = v₁)
  have hinc_card : incEdges.card ≤ G.C.g_1 := by
    have hsub : incEdges ⊆
        (Finset.univ.filter fun e => G.C.srcExt e = v₁) ∪
        (Finset.univ.filter fun e => G.C.dstExt e = v₁) := by
      intro e he
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
      exact he
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (G.C.degExt_le v₁))
  let repKey (e : Fin (G.C.E_host + G.C.H)) (q : Fin (2 ^ s)) :
      Fin (2 * G.C.H) × Fin (2 ^ (G.C.μ - G.C.ϱ)) × ℕ × ℕ :=
    let v₂ := if G.C.srcExt e = v₁ then G.C.dstExt e else G.C.srcExt e
    let g₂ : Fin (2 ^ (G.C.μ - G.C.ϱ)) :=
      ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩
    let q' : ℕ := q.1 % 2 ^ (k - j₁)
    let topK1 : ℕ := (p₁ <<< (k - j₁)) + q'
    let xq : ℕ := topK1 ^^^ ((alphaPerm G.C.ϱ G.α (G.C.shiftExtLo e)).1 >>> (G.C.ϱ - k))
    have hp1_lt : p₁ < 2 ^ j₁ := by
      have hlt := shiftRight_lt_two_pow (alphaPerm G.C.ϱ G.α i₀).2 (Nat.sub_le G.C.ϱ j₁)
      have hsub : G.C.ϱ - (G.C.ϱ - j₁) = j₁ := by omega
      rwa [hsub] at hlt
    have htop1_lt : topK1 < 2 ^ k := by
      have hq'_lt : q' < 2 ^ (k - j₁) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hpow : 2 ^ j₁ * 2 ^ (k - j₁) = 2 ^ k := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hj₁_le_k]
      rw [show topK1 = p₁ * 2 ^ (k - j₁) + q' by simp [topK1, Nat.shiftLeft_eq]]
      have hmul : (p₁ + 1) * 2 ^ (k - j₁) ≤ 2 ^ k := by
        rw [← hpow]; exact Nat.mul_le_mul_right _ hp1_lt
      nlinarith
    have hsh_lt : (alphaPerm G.C.ϱ G.α (G.C.shiftExtLo e)).1 >>> (G.C.ϱ - k) < 2 ^ k := by
      have hlt := shiftRight_lt_two_pow (alphaPerm G.C.ϱ G.α (G.C.shiftExtLo e)).2
        (Nat.sub_le G.C.ϱ k)
      have hsub : G.C.ϱ - (G.C.ϱ - k) = k := by omega
      rwa [hsub] at hlt
    have hxq_lt : xq < 2 ^ k := Nat.xor_lt_two_pow htop1_lt hsh_lt
    have hval_lt : xq <<< (G.C.ϱ - k) < 2 ^ G.C.ϱ := by
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ k * 2 ^ (G.C.ϱ - k) = 2 ^ G.C.ϱ := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hk_le]
      rw [← hpow]
      exact Nat.mul_lt_mul_of_pos_right hxq_lt (Nat.two_pow_pos _)
    let iRep : Fin (2 ^ G.C.ϱ) := (G.C.alphaEquiv G.α).symm ⟨xq <<< (G.C.ϱ - k), hval_lt⟩
    G.colKeyOf v₂ g₂ iRep
  let candKeys := (incEdges ×ˢ (Finset.univ : Finset (Fin (2 ^ s)))).image
    fun eq => repKey eq.1 eq.2
  have hmap_sub : (Finset.univ.filter fun u₂ => G.adj u₁ u₂ = true).image G.hostColKey ⊆ candKeys := by
    intro key2 hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨u₂, hu₂, rfl⟩
    rw [Finset.mem_filter] at hu₂
    rcases (G.adj_iff u₁ u₂).mp hu₂.2 with ⟨_, e, g', i₁, hcase⟩
    have hstep : ∀ (vStart vEnd : Fin (2 * G.C.H)),
        ((G.C.srcExt e = vStart ∧ G.C.dstExt e = vEnd) ∨
         (G.C.dstExt e = vStart ∧ G.C.srcExt e = vEnd)) →
        G.hostColKey u₁ = G.colKeyOf vStart g' i₁ →
        G.hostColKey u₂ = G.colKeyOf vEnd
          ⟨g'.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g'.2 (G.C.shiftExtHi e).2⟩
          ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩ →
        G.hostColKey u₂ ∈ candKeys := by
      intro vStart vEnd hor hk1' hk2'
      have heqK : G.colKeyOf v₁ g₁ i₀ = G.colKeyOf vStart g' i₁ := hkey1.symm.trans hk1'
      dsimp only [colKeyOf] at heqK
      have hvStart : vStart = v₁ := (congrArg Prod.fst heqK).symm
      have hg' : g' = g₁ := (congrArg (fun x => x.2.1) heqK).symm
      have hdep1 : G.colDep vStart g' i₁ = j₁ := (congrArg (fun x => x.2.2.1) heqK).symm
      have hpref1 : G.colPref vStart g' i₁ = p₁ := (congrArg (fun x => x.2.2.2) heqK).symm
      subst vStart; subst g'
      let g₂ : Fin (2 ^ (G.C.μ - G.C.ϱ)) :=
        ⟨g₁.1 ^^^ (G.C.shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (G.C.shiftExtHi e).2⟩
      let i₂ : Fin (2 ^ G.C.ϱ) :=
        ⟨i₁.1 ^^^ (G.C.shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (G.C.shiftExtLo e).2⟩
      have he_inc : e ∈ incEdges := by
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hvEnd : vEnd = (if G.C.srcExt e = v₁ then G.C.dstExt e else G.C.srcExt e) := by
        have hne : G.C.srcExt e ≠ G.C.dstExt e := by
          dsimp only [ColonyPackData.srcExt, ColonyPackData.dstExt]
          split_ifs with hlt
          · intro h; exact G.C.hNoLoopH ⟨e.1, hlt⟩ (Fin.ext (by simpa using congrArg Fin.val h))
          · intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, h2]
        · rw [if_neg (fun hs => hne (hs.trans h1.symm)), h2]
      have hdep2_le : G.colDep vEnd g₂ i₂ ≤ k := by
        have hs2 := G.C.colony_marking_summary.1 G.α vEnd g₂ i₂
        have hsmooth : G.colDep vEnd g₂ i₂ ≤ j₁ + s := by
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hsm := G.C.colony_marking_summary.2.1 G.α e g₁ i₁
            have hle := hsm.2
            change G.colDep (G.C.dstExt e) g₂ i₂ ≤ G.colDep (G.C.srcExt e) g₁ i₁ + s at hle
            rw [h1, h2, hdep1] at hle; exact hle
          · have hsm := G.C.colony_marking_summary.2.1 G.α e g₂ i₂
            have hle := hsm.1
            have hgback : (⟨g₂.1 ^^^ (G.C.shiftExtHi e).1,
                Nat.xor_lt_two_pow g₂.2 (G.C.shiftExtHi e).2⟩ : Fin (2 ^ (G.C.μ - G.C.ϱ))) = g₁ :=
              Fin.ext (by dsimp [g₂]; simp)
            have hiback : (⟨i₂.1 ^^^ (G.C.shiftExtLo e).1,
                Nat.xor_lt_two_pow i₂.2 (G.C.shiftExtLo e).2⟩ : Fin (2 ^ G.C.ϱ)) = i₁ :=
              Fin.ext (by dsimp [i₂]; simp)
            change G.colDep (G.C.srcExt e) g₂ i₂ ≤
              G.colDep (G.C.dstExt e) ⟨g₂.1 ^^^ (G.C.shiftExtHi e).1, _⟩
                ⟨i₂.1 ^^^ (G.C.shiftExtLo e).1, _⟩ + s at hle
            rw [hgback, hiback, h1, h2, hdep1] at hle; exact hle
        exact le_min hsmooth hs2.1
      let a1 := (alphaPerm G.C.ϱ G.α i₁).1 >>> (G.C.ϱ - k)
      let qVal : ℕ := a1 % 2 ^ (k - j₁)
      have hqVal_lt : qVal < 2 ^ s := by
        have hlt1 : qVal < 2 ^ (k - j₁) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hle_exp : k - j₁ ≤ s := by dsimp only [k]; omega
        exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hle_exp)
      let q : Fin (2 ^ s) := ⟨qVal, hqVal_lt⟩
      have hqmod : q.1 % 2 ^ (k - j₁) = qVal := Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
      have ha1_div : a1 >>> (k - j₁) = p₁ := by
        dsimp only [a1]
        rw [shiftRight_shiftRight, show G.C.ϱ - k + (k - j₁) = G.C.ϱ - j₁ by omega]
        rw [← hpref1]; dsimp only [colPref]; rw [hdep1]
      have ha1_eq : (p₁ <<< (k - j₁)) + q.1 % 2 ^ (k - j₁) = a1 := by
        rw [hqmod, ← ha1_div]; exact eq_shiftLeft_add_mod a1 (k - j₁)
      have htop_i2 : (alphaPerm G.C.ϱ G.α i₂).1 >>> (G.C.ϱ - k) =
          a1 ^^^ ((alphaPerm G.C.ϱ G.α (G.C.shiftExtLo e)).1 >>> (G.C.ϱ - k)) := by
        have hxor := G.C.alphaEquiv_xor G.α i₁ (G.C.shiftExtLo e)
        rw [G.C.alphaEquiv_apply, G.C.alphaEquiv_apply, G.C.alphaEquiv_apply] at hxor
        change (alphaPerm G.C.ϱ G.α i₂).1 =
          (alphaPerm G.C.ϱ G.α i₁).1 ^^^ (alphaPerm G.C.ϱ G.α (G.C.shiftExtLo e)).1 at hxor
        rw [hxor, shiftRight_xor]
      have hrep_eq : repKey e q = G.colKeyOf vEnd g₂ i₂ := by
        dsimp only [repKey]
        rw [← hvEnd]
        set iRep : Fin (2 ^ G.C.ϱ) := (G.C.alphaEquiv G.α).symm ⟨_, _⟩
        have htop_rep : (alphaPerm G.C.ϱ G.α iRep).1 >>> (G.C.ϱ - k) =
            (alphaPerm G.C.ϱ G.α i₂).1 >>> (G.C.ϱ - k) := by
          have ha_rep : alphaPerm G.C.ϱ G.α iRep = G.C.alphaEquiv G.α iRep := rfl
          rw [ha_rep, (G.C.alphaEquiv G.α).apply_symm_apply]
          dsimp only
          rw [shiftLeft_shiftRight_cancel, ha1_eq, htop_i2]
        have hpair := G.colDep_eq_of_top_eq vEnd g₂ i₂ iRep k hk_le hdep2_le htop_rep.symm
        dsimp only [colKeyOf]
        rw [hpair.1, hpair.2]
      rw [hk2', ← hrep_eq]
      exact Finset.mem_image.mpr ⟨(e, q), Finset.mem_product.mpr ⟨he_inc, Finset.mem_univ q⟩, rfl⟩
    rcases hcase with ⟨hk1', hk2'⟩ | ⟨hk1', hk2'⟩
    · exact hstep (G.C.srcExt e) (G.C.dstExt e) (Or.inl ⟨rfl, rfl⟩) hk1' hk2'
    · exact hstep (G.C.dstExt e) (G.C.srcExt e) (Or.inr ⟨rfl, rfl⟩) hk1' hk2'
  calc (Finset.univ.filter fun u₂ => G.adj u₁ u₂ = true).card
      = ((Finset.univ.filter fun u₂ => G.adj u₁ u₂ = true).image G.hostColKey).card :=
        (Finset.card_image_of_injective _ G.hostColKey.injective).symm
    _ ≤ candKeys.card := Finset.card_le_card hmap_sub
    _ ≤ (incEdges ×ˢ (Finset.univ : Finset (Fin (2 ^ s)))).card := Finset.card_image_le
    _ = incEdges.card * 2 ^ s := by simp [Finset.card_product]
    _ ≤ G.C.g_1 * 2 ^ s := Nat.mul_le_mul_right _ hinc_card
    _ ≤ G.C.g_col := Nat.le_add_right _ _

/-! ## Section 2b: Colony Bin-Packing, Anchor Detachment, and Graph Construction -/

private abbrev ConnOcc : Type :=
  { o : G.C.InOcc // 0 < G.C.intDeg o.1 o.2.1 o.2.2 }

private noncomputable def nonAncCol (o : G.C.InOcc) : Fin G.numHost :=
  G.colIdxOf ⟨o.1.1, by omega⟩ (hiBits G.C.hϱμ o.2.2) (loBits G.C.hϱμ o.2.2)

private noncomputable def ancCol (o : G.C.InOcc) : Fin G.numHost :=
  G.colIdxOf ⟨G.C.H + o.1.1, by omega⟩ (hiBits G.C.hϱμ o.2.2) (loBits G.C.hϱμ o.2.2)

private lemma hostColKey_nonAncCol_lt (o : G.C.InOcc) :
    (G.hostColKey (G.nonAncCol o)).1.1 < G.C.H := by
  dsimp only [nonAncCol]
  rw [G.hostColKey_colIdxOf]
  exact o.1.2

private lemma hostColKey_ancCol_ge (o : G.C.InOcc) :
    G.C.H ≤ (G.hostColKey (G.ancCol o)).1.1 := by
  dsimp only [ancCol]
  rw [G.hostColKey_colIdxOf]
  dsimp only [colKeyOf]
  omega

private noncomputable def nonAncOccSet (u : Fin G.numHost) : Finset G.C.InOcc :=
  Finset.univ.filter fun o : G.C.InOcc => 0 < G.C.intDeg o.1 o.2.1 o.2.2 ∧ G.nonAncCol o = u

private noncomputable def nonAncOccs (u : Fin G.numHost) : List G.C.InOcc :=
  (G.nonAncOccSet u).toList

private lemma mem_nonAncOccs (u : Fin G.numHost) (o : G.C.InOcc) :
    o ∈ G.nonAncOccs u ↔ 0 < G.C.intDeg o.1 o.2.1 o.2.2 ∧ G.nonAncCol o = u := by
  simp [nonAncOccs, nonAncOccSet]

private lemma nonAncOccs_nodup (u : Fin G.numHost) : (G.nonAncOccs u).Nodup :=
  Finset.nodup_toList _

private lemma nonAncOccs_minDeg (u : Fin G.numHost) (o : G.C.InOcc) (ho : o ∈ G.nonAncOccs u) :
    G.C.u_min ≤ G.C.fullDeg o.1 o.2.1 o.2.2 := by
  have hpos := ((G.mem_nonAncOccs u o).mp ho).1
  rcases G.C.hMinInt o.1 o.2.1 o.2.2 with h0 | hle
  · change G.C.intDeg o.1 o.2.1 o.2.2 = 0 at h0; omega
  · change G.C.u_min ≤ G.C.intDeg o.1 o.2.1 o.2.2 at hle
    dsimp only [ColonyPackData.fullDeg]; omega

private lemma nonAncOccSet_load_le (u : Fin G.numHost) :
    (∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2) ≤ 24 * G.C.D * G.C.T := by
  rcases G.hostColKey_spec u with ⟨v, g, i₀, hkey⟩
  by_cases hv : v.1 < G.C.H
  · let j := G.colDep v g i₀
    let p := G.colPref v g i₀
    let h : Fin G.C.H := ⟨v.1, hv⟩
    let S_i := Finset.univ.filter fun i : Fin (2 ^ G.C.ϱ) =>
      (alphaPerm G.C.ϱ G.α i).1 >>> (G.C.ϱ - j) = p
    have hsum_le : (∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2) ≤
        ∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
          if 0 < G.C.intDeg h s (combineBits g i) then G.C.fullDeg h s (combineBits g i) else 0 := by
      let B : Finset G.C.InOcc :=
        S_i.biUnion fun i =>
          Finset.univ.image fun s : Fin (G.C.numSlots h) => (⟨h, s, combineBits g i⟩ : G.C.InOcc)
      have hsub : G.nonAncOccSet u ⊆ B := by
        intro o ho
        simp only [nonAncOccSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
        have hku : G.hostColKey (G.nonAncCol o) = G.colKeyOf v g i₀ := by rw [ho.2, hkey]
        dsimp only [nonAncCol] at hku
        rw [G.hostColKey_colIdxOf] at hku
        dsimp only [colKeyOf] at hku
        have hv_eq : (⟨o.1.1, by omega⟩ : Fin (2 * G.C.H)) = v := congrArg Prod.fst hku
        have hh_eq : o.1 = h := Fin.ext (by simpa [h] using congrArg Fin.val hv_eq)
        have hg_eq : hiBits G.C.hϱμ o.2.2 = g := congrArg (fun x => x.2.1) hku
        have hj_eq : G.colDep ⟨o.1.1, by omega⟩ (hiBits G.C.hϱμ o.2.2) (loBits G.C.hϱμ o.2.2) = j :=
          congrArg (fun x => x.2.2.1) hku
        have hp_eq : G.colPref ⟨o.1.1, by omega⟩ (hiBits G.C.hϱμ o.2.2) (loBits G.C.hϱμ o.2.2) = p :=
          congrArg (fun x => x.2.2.2) hku
        have hi_mem : loBits G.C.hϱμ o.2.2 ∈ S_i := by
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hp_eq]; dsimp only [colPref]; rw [hj_eq]
        rw [Finset.mem_biUnion]
        refine ⟨loBits G.C.hϱμ o.2.2, hi_mem, Finset.mem_image.mpr ?_⟩
        rcases o with ⟨oh, os, ox⟩
        dsimp only at hh_eq hg_eq hi_mem
        subst hh_eq
        refine ⟨os, Finset.mem_univ _, ?_⟩
        have hcb : combineBits g (loBits G.C.hϱμ ox) = ox := by
          rw [← hg_eq]; exact (bitsSplitEquiv G.C.hϱμ).left_inv ox
        simp only [hcb]
      have hdisj : (S_i : Set (Fin (2 ^ G.C.ϱ))).PairwiseDisjoint
          (fun i => Finset.univ.image fun s : Fin (G.C.numSlots h) =>
            (⟨h, s, combineBits g i⟩ : G.C.InOcc)) := by
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro o ho1 ho2
        rw [Finset.mem_image] at ho1 ho2
        rcases ho1 with ⟨s₁, _, rfl⟩
        rcases ho2 with ⟨s₂, _, heq⟩
        have hcb_eq : combineBits g i₂ = combineBits g i₁ :=
          congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp heq).2)
        have hi_eq : i₂ = i₁ := by
          have h1 := congrArg (loBits G.C.hϱμ) hcb_eq
          have h2 : loBits G.C.hϱμ (combineBits g i₂) = i₂ :=
            congrArg Prod.snd ((bitsSplitEquiv G.C.hϱμ).right_inv (g, i₂))
          have h3 : loBits G.C.hϱμ (combineBits g i₁) = i₁ :=
            congrArg Prod.snd ((bitsSplitEquiv G.C.hϱμ).right_inv (g, i₁))
          rw [h2, h3] at h1; exact h1
        exact hne hi_eq.symm
      calc (∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2)
          = ∑ o ∈ G.nonAncOccSet u,
              if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then G.C.fullDeg o.1 o.2.1 o.2.2 else 0 := by
            apply Finset.sum_congr rfl; intro o ho
            rw [if_pos (Finset.mem_filter.mp ho).2.1]
        _ ≤ ∑ o ∈ B,
              if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then G.C.fullDeg o.1 o.2.1 o.2.2 else 0 :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ i ∈ S_i, ∑ o ∈ Finset.univ.image (fun s : Fin (G.C.numSlots h) =>
              (⟨h, s, combineBits g i⟩ : G.C.InOcc)),
              if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then G.C.fullDeg o.1 o.2.1 o.2.2 else 0 :=
            Finset.sum_biUnion hdisj
        _ = ∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
              if 0 < G.C.intDeg h s (combineBits g i) then G.C.fullDeg h s (combineBits g i) else 0 := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_image]
            intro s₁ _ s₂ _ heq
            exact congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp heq).2)
    have hload := (G.C.colony_marking_summary.1 G.α v g i₀).2.2.1
    have hload_eq : colIntervalLoad (2 * G.C.H) (G.C.μ - G.C.ϱ) G.C.ϱ
        (alphaPerm G.C.ϱ G.α) G.C.loadExt v g j p =
        ((∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
          if 0 < G.C.intDeg h s (combineBits g i) then G.C.fullDeg h s (combineBits g i) else 0 : ℕ) : ℝ) := by
      dsimp only [colIntervalLoad]
      push_cast
      apply Finset.sum_congr rfl; intro i _
      dsimp only [ColonyPackData.loadExt]
      rw [dif_pos hv]; push_cast; rfl
    have hreal : ((∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
        if 0 < G.C.intDeg h s (combineBits g i) then G.C.fullDeg h s (combineBits g i) else 0 : ℕ) : ℝ) ≤
        ((24 * G.C.D * G.C.T : ℕ) : ℝ) := by
      rw [← hload_eq]
      have h24 : 24 * ((G.C.D * G.C.T : ℕ) : ℝ) = ((24 * G.C.D * G.C.T : ℕ) : ℝ) := by
        push_cast; ring
      rw [← h24]; exact hload
    exact le_trans hsum_le (Nat.cast_le.mp hreal)
  · have hempty : G.nonAncOccSet u = ∅ := by
      ext o; simp only [nonAncOccSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨_, hu⟩
      have hlt := G.hostColKey_nonAncCol_lt o
      rw [hu, hkey] at hlt
      exact hv hlt
    rw [hempty, Finset.sum_empty]; exact Nat.zero_le _

private noncomputable def colBins (u : Fin G.numHost) : List (List G.C.InOcc) :=
  greedyPack (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) G.C.T (G.nonAncOccs u)

private lemma colBins_props (u : Fin G.numHost) :
    (G.colBins u).flatten.Perm (G.nonAncOccs u) ∧
    (∀ b ∈ G.colBins u, 1 ≤ b.length ∧ b.length ≤ G.C.M_bin) ∧
    (G.colBins u).length ≤ 100 * G.C.D ∧
    ((G.colBins u).map (binWeight fun o => G.C.fullDeg o.1 o.2.1 o.2.2)).sum ≤ 24 * G.C.D * G.C.T ∧
    ((G.colBins u).map (fun b => (binWeight (fun o => G.C.fullDeg o.1 o.2.1 o.2.2) b) ^ 2)).sum ≤
      (∑ o ∈ G.nonAncOccSet u, (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2) +
      G.C.T * (∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2) := by
  have hp := greedyPack_props (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2)
    G.C.T G.C.u_min G.C.hT G.C.hu1 (G.nonAncOccs u) (G.nonAncOccs_minDeg u)
  have hsum_eq : ((G.nonAncOccs u).map (fun o => G.C.fullDeg o.1 o.2.1 o.2.2)).sum =
      ∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2 := by
    dsimp only [nonAncOccs]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hsq_eq : ((G.nonAncOccs u).map (fun o => (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2)).sum =
      ∑ o ∈ G.nonAncOccSet u, (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2 := by
    dsimp only [nonAncOccs]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hload := G.nonAncOccSet_load_le u
  refine ⟨hp.1, hp.2.1, ?_, ?_, ?_⟩
  · have hdiv : ((G.nonAncOccs u).map (fun o => G.C.fullDeg o.1 o.2.1 o.2.2)).sum / G.C.T ≤
        24 * G.C.D := by
      rw [hsum_eq]
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hload)
    have hD := G.C.hD
    have hlen := hp.2.2.1
    change (G.colBins u).length ≤ 2 * (((G.nonAncOccs u).map _).sum / G.C.T) + 1 at hlen
    omega
  · have hperm : (G.colBins u).flatten.Perm (G.nonAncOccs u) := hp.1
    rw [list_flatten_map_sum (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) (G.colBins u),
        list_perm_map_sum _ hperm, hsum_eq]
    exact hload
  · have h4 := hp.2.2.2
    rw [hsq_eq, hsum_eq] at h4
    exact h4

private lemma colBins_empty_of_ge (u : Fin G.numHost) (hge : G.C.H ≤ (G.hostColKey u).1.1) :
    G.colBins u = [] := by
  have hempty : G.nonAncOccSet u = ∅ := by
    ext o; simp only [nonAncOccSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨_, hu⟩
    have hlt := G.hostColKey_nonAncCol_lt o
    rw [hu] at hlt; omega
  have hnil : G.nonAncOccs u = [] := by
    dsimp only [nonAncOccs]; rw [hempty]; simp
  dsimp only [colBins]; rw [hnil]; rfl

private abbrev AncPort : Type :=
  Σ o : G.ConnOcc, Fin (G.C.extDeg o.1.1 o.1.2.1 o.1.2.2)

private noncomputable def ancPortSet (u : Fin G.numHost) : Finset G.AncPort :=
  Finset.univ.filter fun p : G.AncPort => G.ancCol p.1.1 = u

private lemma ancPortSet_card_le (u : Fin G.numHost) :
    (G.ancPortSet u).card ≤ 12 * G.C.T := by
  rcases G.hostColKey_spec u with ⟨v, g, i₀, hkey⟩
  by_cases hv : v.1 < G.C.H
  · have hempty : G.ancPortSet u = ∅ := by
      ext p; simp only [ancPortSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hu
      have hge := G.hostColKey_ancCol_ge p.1.1
      rw [hu, hkey] at hge; exact absurd hge (not_le_of_gt hv)
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · let j := G.colDep v g i₀
    let p := G.colPref v g i₀
    let h : Fin G.C.H := ⟨v.1 - G.C.H, by omega⟩
    let S_i := Finset.univ.filter fun i : Fin (2 ^ G.C.ϱ) =>
      (alphaPerm G.C.ϱ G.α i).1 >>> (G.C.ϱ - j) = p
    let ancOccSet : Finset G.C.InOcc :=
      Finset.univ.filter fun o : G.C.InOcc => 0 < G.C.intDeg o.1 o.2.1 o.2.2 ∧ G.ancCol o = u
    have hcard_eq : (G.ancPortSet u).card =
        ∑ o ∈ ancOccSet, G.C.extDeg o.1 o.2.1 o.2.2 := by
      let f : G.AncPort → G.C.InOcc := fun q => q.1.1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := ancOccSet)]
      · apply Finset.sum_congr rfl; intro o ho
        have hpos : 0 < G.C.intDeg o.1 o.2.1 o.2.2 := (Finset.mem_filter.mp ho).2.1
        have huo : G.ancCol o = u := (Finset.mem_filter.mp ho).2.2
        have hfib : (G.ancPortSet u).filter (fun q => f q = o) =
            Finset.univ.image (fun k : Fin (G.C.extDeg o.1 o.2.1 o.2.2) =>
              (⟨⟨o, hpos⟩, k⟩ : G.AncPort)) := by
          ext ⟨⟨o', ho'⟩, k⟩
          simp only [ancPortSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          constructor
          · rintro ⟨_, rfl⟩; exact ⟨k, rfl⟩
          · rintro ⟨k', heq⟩
            have ho_eq : o = o' := congrArg (fun z : G.AncPort => z.1.1) heq
            subst ho_eq; exact ⟨huo, rfl⟩
        rw [hfib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injective]
        · simp
        · intro k₁ k₂ heq; exact eq_of_heq (Sigma.ext_iff.mp heq).2
      · intro q hq
        simp only [ancPortSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [ancOccSet, Finset.mem_filter, Finset.mem_univ, true_and, f]
        exact ⟨q.1.2, hq⟩
    have hsum_le : (∑ o ∈ ancOccSet, 2 * G.C.extDeg o.1 o.2.1 o.2.2) ≤
        ∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
          if 0 < G.C.intDeg h s (combineBits g i) then 2 * G.C.extDeg h s (combineBits g i) else 0 := by
      let B : Finset G.C.InOcc :=
        S_i.biUnion fun i =>
          Finset.univ.image fun s : Fin (G.C.numSlots h) => (⟨h, s, combineBits g i⟩ : G.C.InOcc)
      have hsub : ancOccSet ⊆ B := by
        intro o ho
        simp only [ancOccSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
        have hku : G.hostColKey (G.ancCol o) = G.colKeyOf v g i₀ := by rw [ho.2, hkey]
        dsimp only [ancCol] at hku
        rw [G.hostColKey_colIdxOf] at hku
        dsimp only [colKeyOf] at hku
        have hv_eq : (⟨G.C.H + o.1.1, by omega⟩ : Fin (2 * G.C.H)) = v := congrArg Prod.fst hku
        have hh_eq : o.1 = h := Fin.ext (by
          have := congrArg Fin.val hv_eq; dsimp only [h] at this ⊢; omega)
        have hg_eq : hiBits G.C.hϱμ o.2.2 = g := congrArg (fun x => x.2.1) hku
        have hj_eq : G.colDep ⟨G.C.H + o.1.1, by omega⟩ (hiBits G.C.hϱμ o.2.2) (loBits G.C.hϱμ o.2.2) = j :=
          congrArg (fun x => x.2.2.1) hku
        have hp_eq : G.colPref ⟨G.C.H + o.1.1, by omega⟩ (hiBits G.C.hϱμ o.2.2) (loBits G.C.hϱμ o.2.2) = p :=
          congrArg (fun x => x.2.2.2) hku
        have hi_mem : loBits G.C.hϱμ o.2.2 ∈ S_i := by
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hp_eq]; dsimp only [colPref]; rw [hj_eq]
        rw [Finset.mem_biUnion]
        refine ⟨loBits G.C.hϱμ o.2.2, hi_mem, Finset.mem_image.mpr ?_⟩
        rcases o with ⟨oh, os, ox⟩
        dsimp only at hh_eq hg_eq hi_mem
        subst hh_eq
        refine ⟨os, Finset.mem_univ _, ?_⟩
        have hcb : combineBits g (loBits G.C.hϱμ ox) = ox := by
          rw [← hg_eq]; exact (bitsSplitEquiv G.C.hϱμ).left_inv ox
        simp only [hcb]
      have hdisj : (S_i : Set (Fin (2 ^ G.C.ϱ))).PairwiseDisjoint
          (fun i => Finset.univ.image fun s : Fin (G.C.numSlots h) =>
            (⟨h, s, combineBits g i⟩ : G.C.InOcc)) := by
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro o ho1 ho2
        rw [Finset.mem_image] at ho1 ho2
        rcases ho1 with ⟨s₁, _, rfl⟩
        rcases ho2 with ⟨s₂, _, heq⟩
        have hcb_eq : combineBits g i₂ = combineBits g i₁ :=
          congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp heq).2)
        have hi_eq : i₂ = i₁ := by
          have h1 := congrArg (loBits G.C.hϱμ) hcb_eq
          have h2 : loBits G.C.hϱμ (combineBits g i₂) = i₂ :=
            congrArg Prod.snd ((bitsSplitEquiv G.C.hϱμ).right_inv (g, i₂))
          have h3 : loBits G.C.hϱμ (combineBits g i₁) = i₁ :=
            congrArg Prod.snd ((bitsSplitEquiv G.C.hϱμ).right_inv (g, i₁))
          rw [h2, h3] at h1; exact h1
        exact hne hi_eq.symm
      calc (∑ o ∈ ancOccSet, 2 * G.C.extDeg o.1 o.2.1 o.2.2)
          = ∑ o ∈ ancOccSet,
              if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then 2 * G.C.extDeg o.1 o.2.1 o.2.2 else 0 := by
            apply Finset.sum_congr rfl; intro o ho
            rw [if_pos (Finset.mem_filter.mp ho).2.1]
        _ ≤ ∑ o ∈ B,
              if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then 2 * G.C.extDeg o.1 o.2.1 o.2.2 else 0 :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ i ∈ S_i, ∑ o ∈ Finset.univ.image (fun s : Fin (G.C.numSlots h) =>
              (⟨h, s, combineBits g i⟩ : G.C.InOcc)),
              if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then 2 * G.C.extDeg o.1 o.2.1 o.2.2 else 0 :=
            Finset.sum_biUnion hdisj
        _ = ∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
              if 0 < G.C.intDeg h s (combineBits g i) then 2 * G.C.extDeg h s (combineBits g i) else 0 := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_image]
            intro s₁ _ s₂ _ heq
            exact congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp heq).2)
    have hload := (G.C.colony_marking_summary.1 G.α v g i₀).2.2.1
    have hload_eq : colIntervalLoad (2 * G.C.H) (G.C.μ - G.C.ϱ) G.C.ϱ
        (alphaPerm G.C.ϱ G.α) G.C.loadExt v g j p =
        ((G.C.D * ∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
          if 0 < G.C.intDeg h s (combineBits g i) then 2 * G.C.extDeg h s (combineBits g i) else 0 : ℕ) : ℝ) := by
      dsimp only [colIntervalLoad]
      rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [ColonyPackData.loadExt]
      rw [dif_neg hv]; push_cast; rfl
    have hDmul : G.C.D * (∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
        if 0 < G.C.intDeg h s (combineBits g i) then 2 * G.C.extDeg h s (combineBits g i) else 0) ≤
        G.C.D * (24 * G.C.T) := by
      have hreal : ((G.C.D * ∑ i ∈ S_i, ∑ s : Fin (G.C.numSlots h),
          if 0 < G.C.intDeg h s (combineBits g i) then 2 * G.C.extDeg h s (combineBits g i) else 0 : ℕ) : ℝ) ≤
          ((G.C.D * (24 * G.C.T) : ℕ) : ℝ) := by
        rw [← hload_eq]
        have h24 : 24 * ((G.C.D * G.C.T : ℕ) : ℝ) = ((G.C.D * (24 * G.C.T) : ℕ) : ℝ) := by
          push_cast; ring
        rw [← h24]; exact hload
      exact Nat.cast_le.mp hreal
    have h24T := Nat.le_of_mul_le_mul_left hDmul (by have := G.C.hD; omega)
    have h2card : 2 * (G.ancPortSet u).card ≤ 24 * G.C.T := by
      rw [hcard_eq, Finset.mul_sum]; exact le_trans hsum_le h24T
    omega

private lemma ancPortSet_empty_of_lt (u : Fin G.numHost) (hlt : (G.hostColKey u).1.1 < G.C.H) :
    G.ancPortSet u = ∅ := by
  ext p; simp only [ancPortSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hu
  have hge := G.hostColKey_ancCol_ge p.1.1
  rw [hu] at hge; omega

private abbrev BinVert : Type := Σ u : Fin G.numHost, Fin (G.colBins u).length
private abbrev AncVert : Type := { u : Fin G.numHost // 0 < (G.ancPortSet u).card }
private abbrev OutV : Type := G.BinVert ⊕ G.AncVert
private abbrev OrigE : Type := Σ (e : Fin G.C.E) (bx : Fin G.C.μ → Bool), Fin (G.C.width e bx)
private abbrev OutE : Type := G.OrigE ⊕ G.AncPort

private noncomputable def binMember (b : G.BinVert)
    (i : Fin ((G.colBins b.1)[b.2]).length) : G.ConnOcc :=
  ⟨((G.colBins b.1)[b.2])[i], by
    have hmem_b : ((G.colBins b.1)[b.2])[i] ∈ (G.colBins b.1)[b.2] := List.getElem_mem i.2
    have hmem_fl : ((G.colBins b.1)[b.2])[i] ∈ (G.colBins b.1).flatten :=
      List.mem_flatten.mpr ⟨(G.colBins b.1)[b.2], List.getElem_mem b.2.2, hmem_b⟩
    have hmem_occ := (G.colBins_props b.1).1.subset hmem_fl
    exact ((G.mem_nonAncOccs b.1 _).mp hmem_occ).1⟩

private lemma binMember_col (b : G.BinVert) (i : Fin ((G.colBins b.1)[b.2]).length) :
    G.nonAncCol (G.binMember b i).1 = b.1 := by
  have hmem_b : ((G.colBins b.1)[b.2])[i] ∈ (G.colBins b.1)[b.2] := List.getElem_mem i.2
  have hmem_fl : ((G.colBins b.1)[b.2])[i] ∈ (G.colBins b.1).flatten :=
    List.mem_flatten.mpr ⟨(G.colBins b.1)[b.2], List.getElem_mem b.2.2, hmem_b⟩
  have hmem_occ := (G.colBins_props b.1).1.subset hmem_fl
  exact ((G.mem_nonAncOccs b.1 _).mp hmem_occ).2

private lemma list_flatten_nodup_getElem_inj {α : Type} (L : List (List α))
    (hnd : L.flatten.Nodup) (b₁ b₂ : Fin L.length)
    (i₁ : Fin (L[b₁]).length) (i₂ : Fin (L[b₂]).length)
    (heq : (L[b₁])[i₁] = (L[b₂])[i₂]) :
    (⟨b₁, i₁⟩ : Σ b : Fin L.length, Fin (L[b]).length) = ⟨b₂, i₂⟩ := by
  induction L with
  | nil => exact Fin.elim0 b₁
  | cons a rest ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hndA, hndR, hdisj⟩
    cases b₁ using Fin.cases with
    | zero =>
      cases b₂ using Fin.cases with
      | zero =>
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at heq
        have hi : i₁.1 = i₂.1 := (List.Nodup.getElem_inj_iff hndA).mp heq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
      | succ b₂' =>
        exfalso
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ] at heq
        have hm1 : a[i₁.1] ∈ a := List.getElem_mem i₁.2
        have hm2 : rest[b₂'.1][i₂.1] ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest[b₂'.1], List.getElem_mem b₂'.2, List.getElem_mem i₂.2⟩
        rw [← heq] at hm2
        exact hdisj _ hm1 _ hm2 rfl
    | succ b₁' =>
      cases b₂ using Fin.cases with
      | zero =>
        exfalso
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ] at heq
        have hm1 : rest[b₁'.1][i₁.1] ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest[b₁'.1], List.getElem_mem b₁'.2, List.getElem_mem i₁.2⟩
        have hm2 : a[i₂.1] ∈ a := List.getElem_mem i₂.2
        rw [heq] at hm1
        exact hdisj _ hm2 _ hm1 rfl
      | succ b₂' =>
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at heq
        have hres := ih hndR b₁' b₂' i₁ i₂ heq
        have hb : b₁' = b₂' := congrArg Sigma.fst hres
        subst hb
        have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hres).2
        subst hi; rfl

private lemma binMember_bijective :
    Function.Bijective (fun bi : Σ b : G.BinVert, Fin ((G.colBins b.1)[b.2]).length =>
      G.binMember bi.1 bi.2) := by
  constructor
  · rintro ⟨⟨u₁, b₁⟩, i₁⟩ ⟨⟨u₂, b₂⟩, i₂⟩ heq
    have hu : u₁ = u₂ := by
      have h1 := G.binMember_col ⟨u₁, b₁⟩ i₁
      have h2 := G.binMember_col ⟨u₂, b₂⟩ i₂
      dsimp only at h1 h2 heq
      rw [← h1, ← h2, heq]
    subst hu
    have hnd : (G.colBins u₁).flatten.Nodup :=
      ((G.colBins_props u₁).1.nodup_iff).mpr (G.nonAncOccs_nodup u₁)
    have hval : ((G.colBins u₁)[b₁])[i₁] = ((G.colBins u₁)[b₂])[i₂] :=
      congrArg Subtype.val heq
    have hres := list_flatten_nodup_getElem_inj (G.colBins u₁) hnd b₁ b₂ i₁ i₂ hval
    have hb : b₁ = b₂ := congrArg Sigma.fst hres
    subst hb
    have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hres).2
    subst hi; rfl
  · intro o
    let u := G.nonAncCol o.1
    have hmem : o.1 ∈ G.nonAncOccs u := (G.mem_nonAncOccs u o.1).mpr ⟨o.2, rfl⟩
    have hfl : o.1 ∈ (G.colBins u).flatten := (G.colBins_props u).1.symm.subset hmem
    rcases List.mem_flatten.mp hfl with ⟨l, hl, ho⟩
    rcases List.getElem_of_mem hl with ⟨bi, hbi, rfl⟩
    rcases List.getElem_of_mem ho with ⟨ii, hii, ho_eq⟩
    refine ⟨⟨⟨u, ⟨bi, hbi⟩⟩, ⟨ii, hii⟩⟩, Subtype.ext ho_eq⟩

private noncomputable def occToBin :
    G.ConnOcc ≃ Σ b : G.BinVert, Fin ((G.colBins b.1)[b.2]).length :=
  (Equiv.ofBijective _ G.binMember_bijective).symm

private lemma occToBin_spec (o : G.ConnOcc) :
    ((G.colBins (G.occToBin o).1.1)[(G.occToBin o).1.2])[(G.occToBin o).2] = o.1 := by
  have h := (Equiv.ofBijective _ G.binMember_bijective).apply_symm_apply o
  exact congrArg Subtype.val h

private lemma occToBin_col (o : G.ConnOcc) :
    (G.occToBin o).1.1 = G.nonAncCol o.1 := by
  have h := G.binMember_col (G.occToBin o).1 (G.occToBin o).2
  have h2 := (Equiv.ofBijective _ G.binMember_bijective).apply_symm_apply o
  change G.binMember (G.occToBin o).1 (G.occToBin o).2 = o at h2
  rw [h2] at h; exact h.symm

private lemma occToBin_binMember (b : G.BinVert) (i : Fin ((G.colBins b.1)[b.2]).length) :
    G.occToBin (G.binMember b i) = ⟨b, i⟩ :=
  (Equiv.ofBijective _ G.binMember_bijective).symm_apply_apply ⟨b, i⟩

private lemma inOcc_ext {o₁ o₂ : G.C.InOcc}
    (h : (⟨o₁.1, o₁.2.1⟩ : Σ h : Fin G.C.H, Fin (G.C.numSlots h)) = ⟨o₂.1, o₂.2.1⟩)
    (hx : o₁.2.2 = o₂.2.2) : o₁ = o₂ := by
  rcases o₁ with ⟨h₁, s₁, x₁⟩; rcases o₂ with ⟨h₂, s₂, x₂⟩
  dsimp only at h hx
  have hh : h₁ = h₂ := congrArg Sigma.fst h
  subst hh
  have hs : s₁ = s₂ := eq_of_heq (Sigma.ext_iff.mp h).2
  subst hs; subst hx; rfl

private lemma origE_src_pos (e : Fin G.C.E) (bx : Fin G.C.μ → Bool) (k : Fin (G.C.width e bx)) :
    0 < G.C.intDeg (G.C.src e).1 (G.C.src e).2 bx := by
  have hle : G.C.width e bx ≤ G.C.intDeg (G.C.src e).1 (G.C.src e).2 bx :=
    Nat.le_trans
      (Finset.single_le_sum (f := fun e' : Fin G.C.E => G.C.width e' bx)
        (fun _ _ => Nat.zero_le _)
        ((Finset.mem_filter (p := fun e' : Fin G.C.E =>
          G.C.src e' = ⟨(G.C.src e).1, (G.C.src e).2⟩)).mpr ⟨Finset.mem_univ e, rfl⟩))
      (Nat.le_add_right _ _)
  have := k.2; omega

private lemma origE_dst_pos (e : Fin G.C.E) (bx : Fin G.C.μ → Bool) (k : Fin (G.C.width e bx)) :
    0 < G.C.intDeg (G.C.dst e).1 (G.C.dst e).2 (xorVec bx (G.C.shift e)) := by
  have hle : G.C.width e bx ≤ G.C.intDeg (G.C.dst e).1 (G.C.dst e).2 (xorVec bx (G.C.shift e)) := by
    have hinv : xorVec (xorVec bx (G.C.shift e)) (G.C.shift e) = bx := xorVec_invol bx (G.C.shift e)
    have hs := Finset.single_le_sum
      (f := fun e' : Fin G.C.E => G.C.width e' (xorVec (xorVec bx (G.C.shift e)) (G.C.shift e')))
      (fun _ _ => Nat.zero_le _)
      ((Finset.mem_filter (p := fun e' : Fin G.C.E =>
        G.C.dst e' = ⟨(G.C.dst e).1, (G.C.dst e).2⟩)).mpr ⟨Finset.mem_univ e, rfl⟩)
    rw [hinv] at hs
    exact Nat.le_trans hs (Nat.le_add_left _ _)
  have := k.2; omega

private noncomputable def hostOfRaw : G.OutV → Fin G.numHost
  | Sum.inl b => b.1
  | Sum.inr a => a.1

private noncomputable def locIdxRaw : G.OutV → Fin (100 * G.C.D)
  | Sum.inl b => ⟨b.2.1, lt_of_lt_of_le b.2.2 (G.colBins_props b.1).2.2.1⟩
  | Sum.inr _ => ⟨0, by have := G.C.hD; omega⟩

private lemma hostOfRaw_locIdxRaw_inj (v w : G.OutV)
    (hh : G.hostOfRaw v = G.hostOfRaw w) (hl : G.locIdxRaw v = G.locIdxRaw w) : v = w := by
  rcases v with ⟨u₁, b₁⟩ | ⟨u₁, h₁⟩ <;> rcases w with ⟨u₂, b₂⟩ | ⟨u₂, h₂⟩
  · dsimp only [hostOfRaw] at hh; subst hh
    dsimp only [locIdxRaw] at hl
    exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hl))))
  · exfalso; dsimp only [hostOfRaw] at hh; subst hh
    have hlt : (G.hostColKey u₁).1.1 < G.C.H := by
      by_contra hge
      have hlen : (G.colBins u₁).length = 0 := by
        rw [G.colBins_empty_of_ge u₁ (not_lt.mp hge)]; rfl
      have := b₁.2; omega
    have hempA := G.ancPortSet_empty_of_lt u₁ hlt
    rw [hempA, Finset.card_empty] at h₂; omega
  · exfalso; dsimp only [hostOfRaw] at hh; subst hh
    have hlt : (G.hostColKey u₁).1.1 < G.C.H := by
      by_contra hge
      have hlen : (G.colBins u₁).length = 0 := by
        rw [G.colBins_empty_of_ge u₁ (not_lt.mp hge)]; rfl
      have := b₂.2; omega
    have hempA := G.ancPortSet_empty_of_lt u₁ hlt
    rw [hempA, Finset.card_empty] at h₁; omega
  · dsimp only [hostOfRaw] at hh; subst hh; rfl

private noncomputable def ep1Raw : G.OutE → G.OutV
  | Sum.inl ⟨e, bx, k⟩ =>
      Sum.inl (G.occToBin ⟨⟨(G.C.src e).1, (G.C.src e).2, bx⟩, G.origE_src_pos e bx k⟩).1
  | Sum.inr ⟨o, _⟩ => Sum.inl (G.occToBin o).1

private noncomputable def ep2Raw : G.OutE → G.OutV
  | Sum.inl ⟨e, bx, k⟩ =>
      Sum.inl (G.occToBin ⟨⟨(G.C.dst e).1, (G.C.dst e).2, xorVec bx (G.C.shift e)⟩,
        G.origE_dst_pos e bx k⟩).1
  | Sum.inr ⟨o, p⟩ =>
      Sum.inr ⟨G.ancCol o.1, Finset.card_pos.mpr ⟨⟨o, p⟩, by simp [ancPortSet]⟩⟩

private lemma edge_src_ne_dst (e : Fin G.C.E) : (G.C.src e).1 ≠ (G.C.dst e).1 := by
  rcases G.C.hEdgeHost e with ⟨eh, hor, _⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact G.C.hNoLoopH eh
  · rw [h1, h2]; exact (G.C.hNoLoopH eh).symm

private lemma epRaw_noLoop (e : G.OutE) : G.ep1Raw e ≠ G.ep2Raw e := by
  rcases e with ⟨e, bx, k⟩ | ⟨o, p⟩
  · intro heq
    have hhost : G.hostOfRaw (G.ep1Raw (Sum.inl ⟨e, bx, k⟩)) =
        G.hostOfRaw (G.ep2Raw (Sum.inl ⟨e, bx, k⟩)) := congrArg G.hostOfRaw heq
    dsimp only [ep1Raw, ep2Raw, hostOfRaw] at hhost
    rw [G.occToBin_col, G.occToBin_col] at hhost
    have hkey := congrArg G.hostColKey hhost
    dsimp only [nonAncCol] at hkey
    rw [G.hostColKey_colIdxOf, G.hostColKey_colIdxOf] at hkey
    have hv := congrArg (fun z => z.1.1) hkey
    dsimp only [colKeyOf] at hv
    exact G.edge_src_ne_dst e (Fin.ext hv)
  · simp [ep1Raw, ep2Raw]

private lemma epRaw_adj (e : G.OutE) :
    G.hostOfRaw (G.ep1Raw e) = G.hostOfRaw (G.ep2Raw e) ∨
    G.adj (G.hostOfRaw (G.ep1Raw e)) (G.hostOfRaw (G.ep2Raw e)) = true := by
  rcases e with ⟨e, bx, k⟩ | ⟨o, p⟩
  · right
    dsimp only [ep1Raw, ep2Raw, hostOfRaw]
    rw [G.occToBin_col, G.occToBin_col]
    rw [G.adj_iff]
    have hne : G.nonAncCol ⟨(G.C.src e).1, (G.C.src e).2, bx⟩ ≠
        G.nonAncCol ⟨(G.C.dst e).1, (G.C.dst e).2, xorVec bx (G.C.shift e)⟩ := by
      intro heq
      have hkey := congrArg G.hostColKey heq
      dsimp only [nonAncCol] at hkey
      rw [G.hostColKey_colIdxOf, G.hostColKey_colIdxOf] at hkey
      exact G.edge_src_ne_dst e (Fin.ext (congrArg (fun z => z.1.1) hkey))
    rcases G.C.hEdgeHost e with ⟨eh, hor, hsh⟩
    let eExt : Fin (G.C.E_host + G.C.H) := ⟨eh.1, by omega⟩
    have hsrcE : G.C.srcExt eExt = ⟨(G.C.srcH eh).1, by omega⟩ := by
      dsimp only [ColonyPackData.srcExt, eExt]; rw [dif_pos eh.2]
    have hdstE : G.C.dstExt eExt = ⟨(G.C.dstH eh).1, by omega⟩ := by
      dsimp only [ColonyPackData.dstExt, eExt]; rw [dif_pos eh.2]
    have hshHi : G.C.shiftExtHi eExt = hiBits G.C.hϱμ (G.C.shift e) := by
      dsimp only [ColonyPackData.shiftExtHi, eExt]; rw [dif_pos eh.2, hsh]
    have hshLo : G.C.shiftExtLo eExt = loBits G.C.hϱμ (G.C.shift e) := by
      dsimp only [ColonyPackData.shiftExtLo, eExt]; rw [dif_pos eh.2, hsh]
    refine ⟨hne, eExt, hiBits G.C.hϱμ bx, loBits G.C.hϱμ bx, ?_⟩
    have hg2 : (⟨(hiBits G.C.hϱμ bx).1 ^^^ (G.C.shiftExtHi eExt).1,
        Nat.xor_lt_two_pow (hiBits G.C.hϱμ bx).2 (G.C.shiftExtHi eExt).2⟩ :
        Fin (2 ^ (G.C.μ - G.C.ϱ))) = hiBits G.C.hϱμ (xorVec bx (G.C.shift e)) :=
      Fin.ext (by rw [hshHi, hiBits_xor])
    have hi2 : (⟨(loBits G.C.hϱμ bx).1 ^^^ (G.C.shiftExtLo eExt).1,
        Nat.xor_lt_two_pow (loBits G.C.hϱμ bx).2 (G.C.shiftExtLo eExt).2⟩ :
        Fin (2 ^ G.C.ϱ)) = loBits G.C.hϱμ (xorVec bx (G.C.shift e)) :=
      Fin.ext (by rw [hshLo, loBits_xor])
    dsimp only [nonAncCol]
    rw [G.hostColKey_colIdxOf, G.hostColKey_colIdxOf, hg2, hi2]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor
      · rw [hsrcE]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val h1)
      · rw [hdstE]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val h2)
    · right; constructor
      · rw [hdstE]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val h1)
      · rw [hsrcE]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val h2)
  · right
    dsimp only [ep1Raw, ep2Raw, hostOfRaw]
    rw [G.occToBin_col, G.adj_iff]
    have hne : G.nonAncCol o.1 ≠ G.ancCol o.1 := by
      intro heq
      have h1 := G.hostColKey_nonAncCol_lt o.1
      have h2 := G.hostColKey_ancCol_ge o.1
      rw [heq] at h1; omega
    let eExt : Fin (G.C.E_host + G.C.H) := ⟨G.C.E_host + o.1.1.1, by omega⟩
    have hsrcE : G.C.srcExt eExt = ⟨o.1.1.1, by omega⟩ := by
      dsimp only [ColonyPackData.srcExt, eExt]; rw [dif_neg (by omega)]
      exact Fin.ext (by dsimp only; omega)
    have hdstE : G.C.dstExt eExt = ⟨G.C.H + o.1.1.1, by omega⟩ := by
      dsimp only [ColonyPackData.dstExt, eExt]; rw [dif_neg (by omega)]
      exact Fin.ext (by dsimp only; omega)
    have hshHi : (G.C.shiftExtHi eExt).1 = 0 := by
      dsimp only [ColonyPackData.shiftExtHi, eExt]; rw [dif_neg (by omega)]
    have hshLo : (G.C.shiftExtLo eExt).1 = 0 := by
      dsimp only [ColonyPackData.shiftExtLo, eExt]; rw [dif_neg (by omega)]
    refine ⟨hne, eExt, hiBits G.C.hϱμ o.1.2.2, loBits G.C.hϱμ o.1.2.2, Or.inl ⟨?_, ?_⟩⟩
    · dsimp only [nonAncCol]; rw [G.hostColKey_colIdxOf, hsrcE]
    · dsimp only [ancCol]; rw [G.hostColKey_colIdxOf, hdstE]
      have hg2 : (⟨(hiBits G.C.hϱμ o.1.2.2).1 ^^^ (G.C.shiftExtHi eExt).1,
          Nat.xor_lt_two_pow (hiBits G.C.hϱμ o.1.2.2).2 (G.C.shiftExtHi eExt).2⟩ :
          Fin (2 ^ (G.C.μ - G.C.ϱ))) = hiBits G.C.hϱμ o.1.2.2 :=
        Fin.ext (by dsimp only; rw [hshHi, Nat.xor_zero])
      have hi2 : (⟨(loBits G.C.hϱμ o.1.2.2).1 ^^^ (G.C.shiftExtLo eExt).1,
          Nat.xor_lt_two_pow (loBits G.C.hϱμ o.1.2.2).2 (G.C.shiftExtLo eExt).2⟩ :
          Fin (2 ^ G.C.ϱ)) = loBits G.C.hϱμ o.1.2.2 :=
        Fin.ext (by dsimp only; rw [hshLo, Nat.xor_zero])
      rw [hg2, hi2]

private abbrev BinPortType (b : G.BinVert) : Type :=
  Σ (i : Fin ((G.colBins b.1)[b.2]).length),
    let o := ((G.colBins b.1)[b.2])[i]
    Fin (G.C.extDeg o.1 o.2.1 o.2.2) ⊕
    (Σ' (e : Fin G.C.E) (_ : G.C.src e = ⟨o.1, o.2.1⟩), Fin (G.C.width e o.2.2)) ⊕
    (Σ' (e : Fin G.C.E) (_ : G.C.dst e = ⟨o.1, o.2.1⟩),
      Fin (G.C.width e (xorVec o.2.2 (G.C.shift e))))

private noncomputable def binPortToEdge (b : G.BinVert) (p : G.BinPortType b) :
    { e : G.OutE // G.ep1Raw e = Sum.inl b ∨ G.ep2Raw e = Sum.inl b } := by
  rcases p with ⟨i, q | ⟨e, he, k⟩ | ⟨e, he, k⟩⟩
  · refine ⟨Sum.inr ⟨G.binMember b i, q⟩, Or.inl ?_⟩
    dsimp only [ep1Raw]; rw [G.occToBin_binMember]
  · refine ⟨Sum.inl ⟨e, ((G.colBins b.1)[b.2])[i].2.2, k⟩, Or.inl ?_⟩
    dsimp only [ep1Raw]
    have hocc : (⟨⟨(G.C.src e).1, (G.C.src e).2, ((G.colBins b.1)[b.2])[i].2.2⟩,
        G.origE_src_pos e _ k⟩ : G.ConnOcc) = G.binMember b i :=
      Subtype.ext (G.inOcc_ext he rfl)
    rw [hocc, G.occToBin_binMember]
  · refine ⟨Sum.inl ⟨e, xorVec ((G.colBins b.1)[b.2])[i].2.2 (G.C.shift e), k⟩, Or.inr ?_⟩
    dsimp only [ep2Raw]
    have hocc : (⟨⟨(G.C.dst e).1, (G.C.dst e).2,
          xorVec (xorVec ((G.colBins b.1)[b.2])[i].2.2 (G.C.shift e)) (G.C.shift e)⟩,
        G.origE_dst_pos e _ k⟩ : G.ConnOcc) = G.binMember b i :=
      Subtype.ext (G.inOcc_ext he (xorVec_invol _ _))
    rw [hocc, G.occToBin_binMember]

private lemma binPortToEdge_injective (b : G.BinVert) :
    Function.Injective (G.binPortToEdge b) := by
  rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ heq
  have he := congrArg Subtype.val heq
  have hcol_same : ((G.colBins b.1)[b.2])[i₁].1 = ((G.colBins b.1)[b.2])[i₂].1 := by
    have hkey : G.hostColKey (G.nonAncCol (G.binMember b i₁).1) =
        G.hostColKey (G.nonAncCol (G.binMember b i₂).1) := by
      rw [G.binMember_col b i₁, G.binMember_col b i₂]
    dsimp only [nonAncCol] at hkey
    rw [G.hostColKey_colIdxOf, G.hostColKey_colIdxOf] at hkey
    exact Fin.ext (congrArg (fun z => z.1.1) hkey)
  rcases p₁ with q₁ | ⟨e₁, he₁, k₁⟩ | ⟨e₁, he₁, k₁⟩ <;>
  rcases p₂ with q₂ | ⟨e₂, he₂, k₂⟩ | ⟨e₂, he₂, k₂⟩
  · dsimp only [binPortToEdge] at he
    injection he with hp
    have hm : G.binMember b i₁ = G.binMember b i₂ := congrArg Sigma.fst hp
    have hbi := G.binMember_bijective.1 (a₁ := ⟨b, i₁⟩) (a₂ := ⟨b, i₂⟩) hm
    have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hbi).2
    subst hi
    have hq : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp hp).2
    subst hq; rfl
  · dsimp only [binPortToEdge] at he; cases he
  · dsimp only [binPortToEdge] at he; cases he
  · dsimp only [binPortToEdge] at he; cases he
  · dsimp only [binPortToEdge] at he
    injection he with hsig
    have he_eq : e₁ = e₂ := congrArg Sigma.fst hsig
    subst he_eq
    have hrest := eq_of_heq (Sigma.ext_iff.mp hsig).2
    have hbx : ((G.colBins b.1)[b.2])[i₁].2.2 = ((G.colBins b.1)[b.2])[i₂].2.2 :=
      congrArg Sigma.fst hrest
    have hocc_eq : G.binMember b i₁ = G.binMember b i₂ :=
      Subtype.ext (G.inOcc_ext (he₁.symm.trans he₂) hbx)
    have hbi := G.binMember_bijective.1 (a₁ := ⟨b, i₁⟩) (a₂ := ⟨b, i₂⟩) hocc_eq
    have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hbi).2
    subst hi
    have hk : k₁ = k₂ := eq_of_heq (Sigma.ext_iff.mp hrest).2
    subst hk; rfl
  · exfalso
    dsimp only [binPortToEdge] at he
    injection he with hsig
    have he_eq : e₁ = e₂ := congrArg Sigma.fst hsig
    subst he_eq
    exact G.edge_src_ne_dst e₁
      ((congrArg Sigma.fst he₁).trans (hcol_same.trans (congrArg Sigma.fst he₂).symm))
  · dsimp only [binPortToEdge] at he; cases he
  · exfalso
    dsimp only [binPortToEdge] at he
    injection he with hsig
    have he_eq : e₁ = e₂ := congrArg Sigma.fst hsig
    subst he_eq
    exact G.edge_src_ne_dst e₁
      ((congrArg Sigma.fst he₂).trans (hcol_same.symm.trans (congrArg Sigma.fst he₁).symm))
  · dsimp only [binPortToEdge] at he
    injection he with hsig
    have he_eq : e₁ = e₂ := congrArg Sigma.fst hsig
    subst he_eq
    have hrest := eq_of_heq (Sigma.ext_iff.mp hsig).2
    have hbx_xor : xorVec ((G.colBins b.1)[b.2])[i₁].2.2 (G.C.shift e₁) =
        xorVec ((G.colBins b.1)[b.2])[i₂].2.2 (G.C.shift e₁) := congrArg Sigma.fst hrest
    have hbx : ((G.colBins b.1)[b.2])[i₁].2.2 = ((G.colBins b.1)[b.2])[i₂].2.2 := by
      have := congrArg (fun z => xorVec z (G.C.shift e₁)) hbx_xor
      simpa [xorVec_invol] using this
    have hocc_eq : G.binMember b i₁ = G.binMember b i₂ :=
      Subtype.ext (G.inOcc_ext (he₁.symm.trans he₂) hbx)
    have hbi := G.binMember_bijective.1 (a₁ := ⟨b, i₁⟩) (a₂ := ⟨b, i₂⟩) hocc_eq
    have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hbi).2
    subst hi
    have hk : k₁ = k₂ := eq_of_heq (Sigma.ext_iff.mp hrest).2
    subst hk; rfl

private lemma fin_heq_cast {n m : ℕ} (h : n = m) (k : Fin n) : HEq (k.cast h) k := by
  cases h; rfl

private lemma ancPort_ext {o₁ o₂ : G.ConnOcc} (ho : o₁ = o₂)
    (q₁ : Fin (G.C.extDeg o₁.1.1 o₁.1.2.1 o₁.1.2.2))
    (q₂ : Fin (G.C.extDeg o₂.1.1 o₂.1.2.1 o₂.1.2.2)) (hq : q₁.1 = q₂.1) :
    (⟨o₁, q₁⟩ : G.AncPort) = ⟨o₂, q₂⟩ := by
  subst ho; exact Sigma.ext rfl (heq_of_eq (Fin.ext hq))

private lemma binPortToEdge_surjective (b : G.BinVert) :
    Function.Surjective (G.binPortToEdge b) := by
  rintro ⟨e, he⟩
  have hcastElem : ∀ (b' : G.BinVert) (hb' : b' = b) (j : Fin ((G.colBins b'.1)[b'.2]).length),
      ((G.colBins b.1)[b.2])[j.cast (congrArg (fun x : G.BinVert => ((G.colBins x.1)[x.2]).length) hb')] =
        ((G.colBins b'.1)[b'.2])[j] := by
    rintro _ rfl _; rfl
  rcases e with ⟨e, bx, k⟩ | ⟨o, q⟩
  · rcases he with h1 | h2
    · dsimp only [ep1Raw] at h1; injection h1 with hb
      let o : G.ConnOcc := ⟨⟨(G.C.src e).1, (G.C.src e).2, bx⟩, G.origE_src_pos e bx k⟩
      let i : Fin ((G.colBins b.1)[b.2]).length :=
        (G.occToBin o).2.cast (congrArg (fun x : G.BinVert => ((G.colBins x.1)[x.2]).length) hb)
      have hmem : ((G.colBins b.1)[b.2])[i] = o.1 := by
        dsimp only [i]; rw [hcastElem _ hb, G.occToBin_spec o]
      have hsrc : G.C.src e = ⟨((G.colBins b.1)[b.2])[i].1, ((G.colBins b.1)[b.2])[i].2.1⟩ := by
        rw [hmem]
      have hbx : ((G.colBins b.1)[b.2])[i].2.2 = bx := by rw [hmem]
      refine ⟨⟨i, Sum.inr (Sum.inl ⟨e, hsrc, k.cast (congrArg (G.C.width e) hbx.symm)⟩)⟩, Subtype.ext ?_⟩
      dsimp only [binPortToEdge]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Sigma.ext hbx (fin_heq_cast (congrArg (G.C.width e) hbx.symm) k)))
    · dsimp only [ep2Raw] at h2; injection h2 with hb
      let o : G.ConnOcc := ⟨⟨(G.C.dst e).1, (G.C.dst e).2, xorVec bx (G.C.shift e)⟩,
        G.origE_dst_pos e bx k⟩
      let i : Fin ((G.colBins b.1)[b.2]).length :=
        (G.occToBin o).2.cast (congrArg (fun x : G.BinVert => ((G.colBins x.1)[x.2]).length) hb)
      have hmem : ((G.colBins b.1)[b.2])[i] = o.1 := by
        dsimp only [i]; rw [hcastElem _ hb, G.occToBin_spec o]
      have hdst : G.C.dst e = ⟨((G.colBins b.1)[b.2])[i].1, ((G.colBins b.1)[b.2])[i].2.1⟩ := by
        rw [hmem]
      have hbx : xorVec ((G.colBins b.1)[b.2])[i].2.2 (G.C.shift e) = bx := by
        rw [hmem]; exact xorVec_invol bx (G.C.shift e)
      refine ⟨⟨i, Sum.inr (Sum.inr ⟨e, hdst, k.cast (congrArg (G.C.width e) hbx.symm)⟩)⟩, Subtype.ext ?_⟩
      dsimp only [binPortToEdge]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Sigma.ext hbx (fin_heq_cast (congrArg (G.C.width e) hbx.symm) k)))
  · rcases he with h1 | h2
    · dsimp only [ep1Raw] at h1; injection h1 with hb
      let i : Fin ((G.colBins b.1)[b.2]).length :=
        (G.occToBin o).2.cast (congrArg (fun x : G.BinVert => ((G.colBins x.1)[x.2]).length) hb)
      set o' : G.C.InOcc := ((G.colBins b.1)[b.2])[i]
      have hmemV : o' = o.1 := by
        dsimp only [o', i]; rw [hcastElem _ hb, G.occToBin_spec o]
      have hmem : G.binMember b i = o := Subtype.ext hmemV
      have hdeg_eq : G.C.extDeg o.1.1 o.1.2.1 o.1.2.2 = G.C.extDeg o'.1 o'.2.1 o'.2.2 := by
        rw [hmemV]
      refine ⟨⟨i, Sum.inl (q.cast hdeg_eq)⟩, Subtype.ext ?_⟩
      dsimp only [binPortToEdge]
      exact congrArg Sum.inr (G.ancPort_ext hmem _ _ rfl)
    · dsimp only [ep2Raw] at h2; cases h2

private noncomputable def binIncEquiv (b : G.BinVert) :
    { e : G.OutE // G.ep1Raw e = Sum.inl b ∨ G.ep2Raw e = Sum.inl b } ≃ G.BinPortType b :=
  (Equiv.ofBijective (G.binPortToEdge b) ⟨G.binPortToEdge_injective b, G.binPortToEdge_surjective b⟩).symm

private lemma binPortType_card (b : G.BinVert) :
    Fintype.card (G.BinPortType b) =
      binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins b.1)[b.2]) := by
  dsimp only [BinPortType, binWeight]
  rw [Fintype.card_sigma]
  have hof : List.ofFn (fun i : Fin ((G.colBins b.1)[b.2]).length =>
      G.C.fullDeg (((G.colBins b.1)[b.2])[i]).1 (((G.colBins b.1)[b.2])[i]).2.1
        (((G.colBins b.1)[b.2])[i]).2.2) =
      ((G.colBins b.1)[b.2]).map (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2; simp
  rw [← hof, List.sum_ofFn]
  apply Finset.sum_congr rfl; intro i _
  set o := ((G.colBins b.1)[b.2])[i]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  have hc1 : Fintype.card (Σ' (e : Fin G.C.E) (_ : G.C.src e = ⟨o.1, o.2.1⟩), Fin (G.C.width e o.2.2)) =
      ∑ e ∈ Finset.univ.filter (fun e => G.C.src e = ⟨o.1, o.2.1⟩), G.C.width e o.2.2 := by
    let e1 : (Σ' (e : Fin G.C.E) (_ : G.C.src e = ⟨o.1, o.2.1⟩), Fin (G.C.width e o.2.2)) ≃
        Σ e : { e : Fin G.C.E // G.C.src e = ⟨o.1, o.2.1⟩ }, Fin (G.C.width e.1 o.2.2) :=
      { toFun := fun ⟨e, h, k⟩ => ⟨⟨e, h⟩, k⟩
        invFun := fun ⟨⟨e, h⟩, k⟩ => ⟨e, h, k⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.card_congr e1, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_subtype (Finset.univ.filter fun e => G.C.src e = ⟨o.1, o.2.1⟩)
      (fun _ => by simp) (fun e => G.C.width e o.2.2)).symm
  have hc2 : Fintype.card (Σ' (e : Fin G.C.E) (_ : G.C.dst e = ⟨o.1, o.2.1⟩),
        Fin (G.C.width e (xorVec o.2.2 (G.C.shift e)))) =
      ∑ e ∈ Finset.univ.filter (fun e => G.C.dst e = ⟨o.1, o.2.1⟩),
        G.C.width e (xorVec o.2.2 (G.C.shift e)) := by
    let e2 : (Σ' (e : Fin G.C.E) (_ : G.C.dst e = ⟨o.1, o.2.1⟩),
          Fin (G.C.width e (xorVec o.2.2 (G.C.shift e)))) ≃
        Σ e : { e : Fin G.C.E // G.C.dst e = ⟨o.1, o.2.1⟩ },
          Fin (G.C.width e.1 (xorVec o.2.2 (G.C.shift e.1))) :=
      { toFun := fun ⟨e, h, k⟩ => ⟨⟨e, h⟩, k⟩
        invFun := fun ⟨⟨e, h⟩, k⟩ => ⟨e, h, k⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.card_congr e2, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_subtype (Finset.univ.filter fun e => G.C.dst e = ⟨o.1, o.2.1⟩)
      (fun _ => by simp) (fun e => G.C.width e (xorVec o.2.2 (G.C.shift e)))).symm
  rw [hc1, hc2]; rfl

private noncomputable def ancIncEquiv (a : G.AncVert) :
    { e : G.OutE // G.ep1Raw e = Sum.inr a ∨ G.ep2Raw e = Sum.inr a } ≃
      { p : G.AncPort // p ∈ G.ancPortSet a.1 } where
  toFun := fun ⟨e, he⟩ =>
    match e with
    | Sum.inl _ => False.elim (by rcases he with h | h <;> cases h)
    | Sum.inr p => ⟨p, by
        have h : G.ep2Raw (Sum.inr p) = Sum.inr a := he.resolve_left (by simp [ep1Raw])
        dsimp only [ep2Raw] at h; injection h with ha
        simp only [ancPortSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact congrArg Subtype.val ha⟩
  invFun := fun ⟨p, hp⟩ => ⟨Sum.inr p, Or.inr (by
    dsimp only [ep2Raw]
    have hu : G.ancCol p.1.1 = a.1 := (Finset.mem_filter.mp hp).2
    exact congrArg Sum.inr (Subtype.ext hu))⟩
  left_inv := fun ⟨e, he⟩ => by
    rcases e with _ | p <;> rcases he with h | h
    · cases h
    · cases h
    · cases h
    · rfl
  right_inv := fun ⟨p, hp⟩ => rfl

private lemma sum_ancPortSet_card_le :
    (∑ a : G.AncVert, (G.ancPortSet a.1).card) ≤ G.C.nExt := by
  have h1 : (∑ a : G.AncVert, (G.ancPortSet a.1).card) = Fintype.card G.AncPort := by
    rw [Fintype.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p : G.AncPort => (⟨G.ancCol p.1.1,
        Finset.card_pos.mpr ⟨p, by simp [ancPortSet]⟩⟩ : G.AncVert))
      (t := Finset.univ)]
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext p
      rw [ancPortSet, Finset.mem_filter, Finset.mem_filter]
      simp [Subtype.ext_iff]
    · intro _ _; exact Finset.mem_univ _
  rw [h1]
  let f : G.AncPort → Fin G.C.nExt := fun p => G.C.extWire p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨h₁, s₁, x₁⟩, hp₁⟩, q₁⟩ ⟨⟨⟨h₂, s₂, x₂⟩, hp₂⟩, q₂⟩ heq
    have h := G.C.hExtInj h₁ s₁ x₁ q₁ h₂ s₂ x₂ q₂ heq
    have hh : h₁ = h₂ := congrArg Sigma.fst h
    subst hh
    have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
    have hs : s₁ = s₂ := congrArg Sigma.fst h2
    subst hs
    have h3 := eq_of_heq (Sigma.ext_iff.mp h2).2
    have hx : x₁ = x₂ := congrArg Sigma.fst h3
    subst hx
    have hq : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp h3).2
    subst hq; rfl
  simpa using Fintype.card_le_of_injective f hinj

private lemma sq_deg_raw_le :
    (∑ b : G.BinVert,
        (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins b.1)[b.2])) ^ 2) +
    (∑ a : G.AncVert, (2 * (G.ancPortSet a.1).card) ^ 2) ≤ G.C.W * G.C.T := by
  have hpart : ∀ f : G.C.InOcc → ℕ,
      (∑ u : Fin G.numHost, ∑ o ∈ G.nonAncOccSet u, f o) =
        ∑ h : Fin G.C.H, ∑ s : Fin (G.C.numSlots h), ∑ x : Fin G.C.μ → Bool,
          if 0 < G.C.intDeg h s x then f ⟨h, s, x⟩ else 0 := by
    intro f
    have h1 : (∑ u : Fin G.numHost, ∑ o ∈ G.nonAncOccSet u, f o) =
        ∑ o ∈ Finset.univ.filter (fun o : G.C.InOcc => 0 < G.C.intDeg o.1 o.2.1 o.2.2), f o := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := G.nonAncCol) (t := Finset.univ)]
      · apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext o; simp [nonAncOccSet]
      · intro _ _; exact Finset.mem_univ _
    rw [h1, Finset.sum_filter, Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro h _
    rw [Fintype.sum_prod_type]
  have hbin : (∑ b : G.BinVert,
      (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins b.1)[b.2])) ^ 2) ≤
      2 * G.C.L * G.C.T := by
    rw [Fintype.sum_sigma]
    have hstep : ∀ u : Fin G.numHost,
        (∑ i : Fin (G.colBins u).length,
          (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins u)[i])) ^ 2) ≤
        (∑ o ∈ G.nonAncOccSet u, (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2) +
        G.C.T * (∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2) := by
      intro u
      have hof : List.ofFn (fun i : Fin (G.colBins u).length =>
          (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins u)[i])) ^ 2) =
          (G.colBins u).map (fun b => (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) b) ^ 2) := by
        apply List.ext_getElem (by simp); intro n h1 h2; simp
      rw [← List.sum_ofFn, hof]
      exact (G.colBins_props u).2.2.2.2
    calc (∑ u : Fin G.numHost, ∑ i : Fin (G.colBins u).length,
            (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins u)[i])) ^ 2)
        ≤ ∑ u : Fin G.numHost,
            ((∑ o ∈ G.nonAncOccSet u, (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2) +
              G.C.T * (∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2)) :=
          Finset.sum_le_sum fun u _ => hstep u
      _ = (∑ u : Fin G.numHost, ∑ o ∈ G.nonAncOccSet u, (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2) +
          G.C.T * (∑ u : Fin G.numHost, ∑ o ∈ G.nonAncOccSet u, G.C.fullDeg o.1 o.2.1 o.2.2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ G.C.L * G.C.T + G.C.T * G.C.L := by
          rw [hpart (fun o => (G.C.fullDeg o.1 o.2.1 o.2.2) ^ 2),
              hpart (fun o => G.C.fullDeg o.1 o.2.1 o.2.2)]
          exact Nat.add_le_add G.C.hSqLoad (Nat.mul_le_mul_left G.C.T G.C.hTotLoad)
      _ = 2 * G.C.L * G.C.T := by ring
  have hanc : (∑ a : G.AncVert, (2 * (G.ancPortSet a.1).card) ^ 2) ≤ G.C.L * G.C.T := by
    calc (∑ a : G.AncVert, (2 * (G.ancPortSet a.1).card) ^ 2)
        ≤ ∑ a : G.AncVert, (48 * G.C.T) * (G.ancPortSet a.1).card := by
          apply Finset.sum_le_sum; intro a _
          have hle := G.ancPortSet_card_le a.1
          nlinarith
      _ = 48 * G.C.T * ∑ a : G.AncVert, (G.ancPortSet a.1).card := by rw [← Finset.mul_sum]
      _ ≤ 48 * G.C.T * G.C.nExt := Nat.mul_le_mul_left _ G.sum_ancPortSet_card_le
      _ = 48 * G.C.nExt * G.C.T := by ring
      _ ≤ 48 * G.C.D * G.C.nExt * G.C.T := by
          have hD := G.C.hD
          have h1 : 48 * G.C.nExt ≤ 48 * G.C.D * G.C.nExt := by nlinarith
          exact Nat.mul_le_mul_right G.C.T h1
      _ ≤ G.C.L * G.C.T := Nat.mul_le_mul_right G.C.T G.C.hExtSize
  have : 2 * G.C.L * G.C.T + G.C.L * G.C.T ≤ G.C.W * G.C.T := by
    dsimp only [ColonyPackData.W]; nlinarith
  omega

private def ancBit (p : G.AncPort) : Fin G.C.nExt :=
  G.C.extWire p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2

private lemma ancBit_injective : Function.Injective G.ancBit := by
  rintro ⟨⟨⟨h₁, s₁, x₁⟩, hp₁⟩, q₁⟩ ⟨⟨⟨h₂, s₂, x₂⟩, hp₂⟩, q₂⟩ heq
  have h := G.C.hExtInj h₁ s₁ x₁ q₁ h₂ s₂ x₂ q₂ heq
  have hh : h₁ = h₂ := congrArg Sigma.fst h
  subst hh
  have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
  have hs : s₁ = s₂ := congrArg Sigma.fst h2
  subst hs
  have h3 := eq_of_heq (Sigma.ext_iff.mp h2).2
  have hx : x₁ = x₂ := congrArg Sigma.fst h3
  subst hx
  have hq : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp h3).2
  subst hq; rfl

private noncomputable def assEquiv (numIntEdges : ℕ) (eE : G.OutE ≃ Fin numIntEdges) :
    (Fin numIntEdges → Bool) ≃
      (((e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool) ×
        (G.AncPort → Bool)) where
  toFun a := (fun e bx k => a (eE (Sum.inl ⟨e, bx, k⟩)), fun p => a (eE (Sum.inr p)))
  invFun pa e := match eE.symm e with
    | Sum.inl ⟨e0, bx, k⟩ => pa.1 e0 bx k
    | Sum.inr p => pa.2 p
  left_inv a := by
    funext e; dsimp only
    rcases h : eE.symm e with ⟨e0, bx, k⟩ | p
    · dsimp only; rw [← h, eE.apply_symm_apply]
    · dsimp only; rw [← h, eE.apply_symm_apply]
  right_inv pa := by
    apply Prod.ext
    · funext e bx k; dsimp only; rw [eE.symm_apply_apply]
    · funext p; dsimp only; rw [eE.symm_apply_apply]

private lemma assEquiv_symm_inl (numIntEdges : ℕ) (eE : G.OutE ≃ Fin numIntEdges)
    (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool)
    (aAnc : G.AncPort → Bool) (e : Fin G.C.E) (bx : Fin G.C.μ → Bool) (k : Fin (G.C.width e bx)) :
    (G.assEquiv numIntEdges eE).symm (assign, aAnc) (eE (Sum.inl ⟨e, bx, k⟩)) = assign e bx k := by
  change (match eE.symm (eE (Sum.inl ⟨e, bx, k⟩)) with
    | Sum.inl ⟨e0, bx, k⟩ => assign e0 bx k | Sum.inr p => aAnc p) = assign e bx k
  rw [eE.symm_apply_apply]

private lemma assEquiv_symm_inr (numIntEdges : ℕ) (eE : G.OutE ≃ Fin numIntEdges)
    (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool)
    (aAnc : G.AncPort → Bool) (p : G.AncPort) :
    (G.assEquiv numIntEdges eE).symm (assign, aAnc) (eE (Sum.inr p)) = aAnc p := by
  change (match eE.symm (eE (Sum.inr p)) with
    | Sum.inl ⟨e0, bx, k⟩ => assign e0 bx k | Sum.inr p => aAnc p) = aAnc p
  rw [eE.symm_apply_apply]

private lemma eval_anc_prod
    (K : Type) [Field K]
    (numVerts numIntEdges : ℕ)
    (eE : G.OutE ≃ Fin numIntEdges)
    (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin G.C.nExt)
    (isAnchor : Fin numVerts → Bool)
    (outExtDeg : Fin numVerts → ℕ)
    (hAncDeg : ∀ v : Fin numVerts, isAnchor v = true → deg v = 2 * outExtDeg v)
    (ancPortAt : ∀ (v : Fin numVerts), isAnchor v = true → Fin (outExtDeg v) → G.AncPort)
    (hAncPortAt_bij : Function.Bijective
      (fun vq : Σ v : { v : Fin numVerts // isAnchor v = true }, Fin (outExtDeg v.1) =>
        ancPortAt vq.1.1 vq.1.2 vq.2))
    (hAncWireExt : ∀ (v : Fin numVerts) (ha : isAnchor v = true) (q : Fin (outExtDeg v)),
      wire v ⟨q.1, by have := hAncDeg v ha; omega⟩ = Sum.inr (G.ancBit (ancPortAt v ha q)))
    (hAncWireInt : ∀ (v : Fin numVerts) (ha : isAnchor v = true) (q : Fin (outExtDeg v)),
      wire v ⟨outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩ =
        Sum.inl (eE (Sum.inr (ancPortAt v ha q))))
    (x : Fin G.C.nExt → Bool)
    (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool)
    (aAnc : G.AncPort → Bool) :
    (∏ v : { v : Fin numVerts // isAnchor v = true },
      relayIdTab K (outExtDeg v.1) (fun q =>
        match wire v.1 (q.cast (hAncDeg v.1 v.2).symm) with
        | Sum.inl e => (G.assEquiv numIntEdges eE).symm (assign, aAnc) e
        | Sum.inr b => x b)) =
    if aAnc = (fun p : G.AncPort => x (G.ancBit p)) then 1 else 0 := by
  have hterm : ∀ v : { v : Fin numVerts // isAnchor v = true },
      relayIdTab K (outExtDeg v.1) (fun q =>
        match wire v.1 (q.cast (hAncDeg v.1 v.2).symm) with
        | Sum.inl e => (G.assEquiv numIntEdges eE).symm (assign, aAnc) e
        | Sum.inr b => x b) =
      if ∀ q : Fin (outExtDeg v.1),
          x (G.ancBit (ancPortAt v.1 v.2 q)) = aAnc (ancPortAt v.1 v.2 q)
      then 1 else 0 := by
    intro v
    dsimp only [relayIdTab]
    congr 1; apply propext
    refine forall_congr' fun q => ?_
    have hc1 : (Fin.cast (hAncDeg v.1 v.2).symm
        ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_mul_of_pos_left (outExtDeg v.1) Nat.zero_lt_two)⟩ :
        Fin (deg v.1)) = ⟨q.1, by have := hAncDeg v.1 v.2; omega⟩ := rfl
    have hc2 : (Fin.cast (hAncDeg v.1 v.2).symm
        ⟨outExtDeg v.1 + q.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (outExtDeg v.1))
          (Nat.two_mul (outExtDeg v.1)).symm⟩ :
        Fin (deg v.1)) = ⟨outExtDeg v.1 + q.1, by have := hAncDeg v.1 v.2; omega⟩ := rfl
    rw [hc1, hc2, hAncWireExt v.1 v.2 q, hAncWireInt v.1 v.2 q]
    dsimp only
    rw [G.assEquiv_symm_inr]
  simp_rw [hterm]
  by_cases heq : aAnc = (fun p : G.AncPort => x (G.ancBit p))
  · rw [if_pos heq]
    apply Finset.prod_eq_one; intro v _
    rw [if_pos (fun q => by rw [heq])]
  · rw [if_neg heq]
    have hne : ∃ p : G.AncPort, x (G.ancBit p) ≠ aAnc p := by
      by_contra hall; push Not at hall
      exact heq (funext fun p => (hall p).symm)
    rcases hne with ⟨p, hp⟩
    rcases hAncPortAt_bij.2 p with ⟨⟨v, q⟩, hvq⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [if_neg]
    intro hall; exact hp (hvq ▸ hall q)

private lemma eval_recombine
    (K : Type) [Field K]
    (table : ∀ (h : Fin G.C.H) (s : Fin (G.C.numSlots h)) (x : Fin G.C.μ → Bool),
      (Fin (G.C.extDeg h s x) → Bool) →
      ((e : Fin G.C.E) → G.C.src e = ⟨h, s⟩ → Fin (G.C.width e x) → Bool) →
      ((e : Fin G.C.E) → G.C.dst e = ⟨h, s⟩ → Fin (G.C.width e (xorVec x (G.C.shift e))) → Bool) → K)
    (x : Fin G.C.nExt → Bool)
    (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool) :
    (∏ o : G.ConnOcc,
      table o.1.1 o.1.2.1 o.1.2.2
        (fun p => x (G.C.extWire o.1.1 o.1.2.1 o.1.2.2 p))
        (fun e _ b => assign e o.1.2.2 b)
        (fun e _ b => assign e (xorVec o.1.2.2 (G.C.shift e)) b)) *
    (∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
      if h0 : G.C.intDeg h s bx = 0 then
        table h s bx (fun p => x (G.C.extWire h s bx p))
          (fun e he b => False.elim (by
            have hle : G.C.width e bx ≤ G.C.intDeg h s bx :=
              Nat.le_trans
                (Finset.single_le_sum (f := fun e' : Fin G.C.E => G.C.width e' bx)
                  (fun _ _ => Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                (Nat.le_add_right _ _)
            have := b.2; omega))
          (fun e he b => False.elim (by
            have hle : G.C.width e (xorVec bx (G.C.shift e)) ≤ G.C.intDeg h s bx :=
              Nat.le_trans
                (Finset.single_le_sum
                  (f := fun e' : Fin G.C.E => G.C.width e' (xorVec bx (G.C.shift e')))
                  (fun _ _ => Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                (Nat.le_add_left _ _)
            have := b.2; omega))
      else 1) =
    ∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
      table h s bx (fun p => x (G.C.extWire h s bx p))
        (fun e _ b => assign e bx b)
        (fun e _ b => assign e (xorVec bx (G.C.shift e)) b) := by
  let evalOcc (o : G.C.InOcc) : K :=
    table o.1 o.2.1 o.2.2
      (fun p => x (G.C.extWire o.1 o.2.1 o.2.2 p))
      (fun e _ b => assign e o.2.2 b)
      (fun e _ b => assign e (xorVec o.2.2 (G.C.shift e)) b)
  have hiso : (∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
      if h0 : G.C.intDeg h s bx = 0 then
        table h s bx (fun p => x (G.C.extWire h s bx p))
          (fun e he b => False.elim (by
            have hle : G.C.width e bx ≤ G.C.intDeg h s bx :=
              Nat.le_trans
                (Finset.single_le_sum (f := fun e' : Fin G.C.E => G.C.width e' bx)
                  (fun _ _ => Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                (Nat.le_add_right _ _)
            have := b.2; omega))
          (fun e he b => False.elim (by
            have hle : G.C.width e (xorVec bx (G.C.shift e)) ≤ G.C.intDeg h s bx :=
              Nat.le_trans
                (Finset.single_le_sum
                  (f := fun e' : Fin G.C.E => G.C.width e' (xorVec bx (G.C.shift e')))
                  (fun _ _ => Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                (Nat.le_add_left _ _)
            have := b.2; omega))
      else 1) =
    ∏ o : G.C.InOcc, if G.C.intDeg o.1 o.2.1 o.2.2 = 0 then evalOcc o else 1 := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl; intro h _
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro s _
    apply Finset.prod_congr rfl; intro bx _
    split_ifs with h0
    · dsimp only [evalOcc]; congr 1
      · funext e he b; exfalso
        have hle : G.C.width e bx ≤ G.C.intDeg h s bx :=
          Nat.le_trans
            (Finset.single_le_sum (f := fun e' : Fin G.C.E => G.C.width e' bx)
              (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
            (Nat.le_add_right _ _)
        have := b.2; omega
      · funext e he b; exfalso
        have hle : G.C.width e (xorVec bx (G.C.shift e)) ≤ G.C.intDeg h s bx :=
          Nat.le_trans
            (Finset.single_le_sum
              (f := fun e' : Fin G.C.E => G.C.width e' (xorVec bx (G.C.shift e')))
              (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
            (Nat.le_add_left _ _)
        have := b.2; omega
    · rfl
  have hconn : (∏ o : G.ConnOcc, evalOcc o.1) =
      ∏ o : G.C.InOcc, if 0 < G.C.intDeg o.1 o.2.1 o.2.2 then evalOcc o else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (Finset.univ.filter fun o : G.C.InOcc =>
      0 < G.C.intDeg o.1 o.2.1 o.2.2) (fun _ => by simp) evalOcc).symm
  have hrhs : (∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
      table h s bx (fun p => x (G.C.extWire h s bx p))
        (fun e _ b => assign e bx b)
        (fun e _ b => assign e (xorVec bx (G.C.shift e)) b)) =
    ∏ o : G.C.InOcc, evalOcc o := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl; intro h _
    rw [Fintype.prod_prod_type]
  change (∏ o : G.ConnOcc, evalOcc o.1) * _ = _
  rw [hiso, hconn, hrhs, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro o _
  by_cases h0 : G.C.intDeg o.1 o.2.1 o.2.2 = 0
  · rw [if_neg (by omega), if_pos h0, one_mul]
  · rw [if_pos (by omega), if_neg h0, mul_one]

private lemma eval_bundled_network
    (K : Type) [Field K]
    (numVerts numIntEdges : ℕ)
    (eE : G.OutE ≃ Fin numIntEdges)
    (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin G.C.nExt)
    (hInt : ∀ e : Fin numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hExt : ∀ b : Fin G.C.nExt,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
    (isAnchor : Fin numVerts → Bool)
    (outExtDeg : Fin numVerts → ℕ)
    (hAncDeg : ∀ v : Fin numVerts, isAnchor v = true → deg v = 2 * outExtDeg v)
    (ancPortAt : ∀ (v : Fin numVerts), isAnchor v = true → Fin (outExtDeg v) → G.AncPort)
    (hAncPortAt_bij : Function.Bijective
      (fun vq : Σ v : { v : Fin numVerts // isAnchor v = true }, Fin (outExtDeg v.1) =>
        ancPortAt vq.1.1 vq.1.2 vq.2))
    (hAncWireExt : ∀ (v : Fin numVerts) (ha : isAnchor v = true) (q : Fin (outExtDeg v)),
      wire v ⟨q.1, by have := hAncDeg v ha; omega⟩ = Sum.inr (G.ancBit (ancPortAt v ha q)))
    (hAncWireInt : ∀ (v : Fin numVerts) (ha : isAnchor v = true) (q : Fin (outExtDeg v)),
      wire v ⟨outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩ =
        Sum.inl (eE (Sum.inr (ancPortAt v ha q))))
    (binMembers : Fin numVerts → List G.C.InOcc)
    (binOf : G.ConnOcc ≃
      Σ v : { v : Fin numVerts // isAnchor v = false }, Fin (binMembers v.1).length)
    (hBinOf_mem : ∀ o : G.ConnOcc, (binMembers (binOf o).1.1)[(binOf o).2] = o.1)
    (binPortEquiv : ∀ (v : Fin numVerts), isAnchor v = false →
      Fin (deg v) ≃
        Σ (i : Fin (binMembers v).length),
          let o := (binMembers v)[i]
          Fin (G.C.extDeg o.1 o.2.1 o.2.2) ⊕
          (Σ' (e : Fin G.C.E) (_ : G.C.src e = ⟨o.1, o.2.1⟩), Fin (G.C.width e o.2.2)) ⊕
          (Σ' (e : Fin G.C.E) (_ : G.C.dst e = ⟨o.1, o.2.1⟩),
            Fin (G.C.width e (xorVec o.2.2 (G.C.shift e)))))
    (table : ∀ (h : Fin G.C.H) (s : Fin (G.C.numSlots h)) (x : Fin G.C.μ → Bool),
      (Fin (G.C.extDeg h s x) → Bool) →
      ((e : Fin G.C.E) → G.C.src e = ⟨h, s⟩ → Fin (G.C.width e x) → Bool) →
      ((e : Fin G.C.E) → G.C.dst e = ⟨h, s⟩ → Fin (G.C.width e (xorVec x (G.C.shift e))) → Bool) → K)
    (x : Fin G.C.nExt → Bool)
    (hBinFactor : ∀ (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool)
      (v : Fin numVerts) (hv : isAnchor v = false),
      (∏ i : Fin (binMembers v).length,
        let o := (binMembers v)[i]
        let rd := fun p =>
          Sum.elim ((G.assEquiv numIntEdges eE).symm (assign, fun p => x (G.ancBit p))) x
            (wire v ((binPortEquiv v hv).symm ⟨i, p⟩))
        table o.1 o.2.1 o.2.2
          (fun p => rd (Sum.inl p))
          (fun e he b => rd (Sum.inr (Sum.inl ⟨e, he, b⟩)))
          (fun e he b => rd (Sum.inr (Sum.inr ⟨e, he, b⟩)))) =
      ∏ i : Fin (binMembers v).length,
        let o := (binMembers v)[i]
        table o.1 o.2.1 o.2.2
          (fun p => x (G.C.extWire o.1 o.2.1 o.2.2 p))
          (fun e _ b => assign e o.2.2 b)
          (fun e _ b => assign e (xorVec o.2.2 (G.C.shift e)) b)) :
    let Nout : TensorNet K G.C.nExt :=
      { numVerts := numVerts
        numIntEdges := numIntEdges
        deg := deg
        wire := wire
        int_deg_le_two := hInt
        ext_deg_le_one := hExt
        table := fun v y =>
          if ha : isAnchor v = true then
            relayIdTab K (outExtDeg v) (fun q => y (q.cast (hAncDeg v ha).symm))
          else
            ∏ i : Fin (binMembers v).length,
              let o := (binMembers v)[i]
              let rd := fun p =>
                y ((binPortEquiv v (Bool.eq_false_iff.mpr ha)).symm ⟨i, p⟩)
              table o.1 o.2.1 o.2.2
                (fun p => rd (Sum.inl p))
                (fun e he b => rd (Sum.inr (Sum.inl ⟨e, he, b⟩)))
                (fun e he b => rd (Sum.inr (Sum.inr ⟨e, he, b⟩))) }
    Nout.eval x *
      (∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
        if h0 : G.C.intDeg h s bx = 0 then
          table h s bx (fun p => x (G.C.extWire h s bx p))
            (fun e he b => False.elim (by
              have hle : G.C.width e bx ≤ G.C.intDeg h s bx :=
                Nat.le_trans
                  (Finset.single_le_sum (f := fun e' : Fin G.C.E => G.C.width e' bx)
                    (fun _ _ => Nat.zero_le _)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                  (Nat.le_add_right _ _)
              have := b.2; omega))
            (fun e he b => False.elim (by
              have hle : G.C.width e (xorVec bx (G.C.shift e)) ≤ G.C.intDeg h s bx :=
                Nat.le_trans
                  (Finset.single_le_sum
                    (f := fun e' : Fin G.C.E => G.C.width e' (xorVec bx (G.C.shift e')))
                    (fun _ _ => Nat.zero_le _)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                  (Nat.le_add_left _ _)
              have := b.2; omega))
        else 1) =
    ∑ assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool,
      ∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
        table h s bx (fun p => x (G.C.extWire h s bx p))
          (fun e _ b => assign e bx b)
          (fun e _ b => assign e (xorVec bx (G.C.shift e)) b) := by
  intro Nout
  let : Fintype (G.AncPort → Bool) := Fintype.ofFinite _
  let eAss := G.assEquiv numIntEdges eE
  let eVertSplit : Fin numVerts ≃
      { v : Fin numVerts // isAnchor v = true } ⊕ { v : Fin numVerts // isAnchor v = false } :=
    { toFun := fun v =>
        if ha : isAnchor v = true then Sum.inl ⟨v, ha⟩
        else Sum.inr ⟨v, Bool.eq_false_iff.mpr ha⟩
      invFun := fun s => match s with | Sum.inl v => v.1 | Sum.inr v => v.1
      left_inv := fun v => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
        · dsimp only; rw [dif_pos hv]
        · dsimp only; rw [dif_neg (by rw [hv]; decide)] }
  let evalOcc (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool)
      (o : G.C.InOcc) : K :=
    table o.1 o.2.1 o.2.2
      (fun p => x (G.C.extWire o.1 o.2.1 o.2.2 p))
      (fun e _ b => assign e o.2.2 b)
      (fun e _ b => assign e (xorVec o.2.2 (G.C.shift e)) b)
  let aTarget : G.AncPort → Bool := fun p => x (G.ancBit p)
  have hevalN : Nout.eval x =
      ∑ assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool,
        ∏ o : G.ConnOcc, evalOcc assign o.1 := by
    dsimp only [TensorNet.eval]
    rw [Fintype.sum_equiv eAss _ (fun pa =>
      ∏ v : Fin numVerts, Nout.table v (fun p => match wire v p with
        | Sum.inl e => (eAss.symm pa) e | Sum.inr b => x b))
      (fun a => by
        apply Finset.prod_congr rfl; intro v _
        congr 1; funext p; rw [eAss.symm_apply_apply]
        change Sum.elim a x (wire v p) = _
        cases wire v p <;> rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro assign _
    let binF (aAnc : G.AncPort → Bool) : K :=
      ∏ v : { v : Fin numVerts // isAnchor v = false },
        Nout.table v.1 (fun p => match wire v.1 p with
          | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b)
    have hsplit : ∀ aAnc : G.AncPort → Bool,
        (∏ v : Fin numVerts, Nout.table v (fun p => match wire v p with
          | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b)) =
        if aAnc = aTarget then binF aAnc else 0 := by
      intro aAnc
      rw [Fintype.prod_equiv eVertSplit _ (fun s =>
        Nout.table (eVertSplit.symm s) (fun p => match wire (eVertSplit.symm s) p with
          | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b))
        (fun v => by rw [eVertSplit.symm_apply_apply])]
      rw [Fintype.prod_sum_type]
      have hsplitL : (∏ v : { v : Fin numVerts // isAnchor v = true },
          Nout.table (eVertSplit.symm (Sum.inl v)) (fun p =>
            match wire (eVertSplit.symm (Sum.inl v)) p with
            | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b)) =
          ∏ v : { v : Fin numVerts // isAnchor v = true },
            Nout.table v.1 (fun p =>
              match wire v.1 p with
              | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b) := rfl
      have hsplitR : (∏ v : { v : Fin numVerts // isAnchor v = false },
          Nout.table (eVertSplit.symm (Sum.inr v)) (fun p =>
            match wire (eVertSplit.symm (Sum.inr v)) p with
            | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b)) = binF aAnc := rfl
      rw [hsplitL, hsplitR]
      have hanc : (∏ v : { v : Fin numVerts // isAnchor v = true },
          Nout.table v.1 (fun p => match wire v.1 p with
            | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b)) =
          if aAnc = aTarget then 1 else 0 := by
        have heq1 : (∏ v : { v : Fin numVerts // isAnchor v = true },
            Nout.table v.1 (fun p => match wire v.1 p with
              | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b)) =
          ∏ v : { v : Fin numVerts // isAnchor v = true },
            relayIdTab K (outExtDeg v.1) (fun q =>
              match wire v.1 (q.cast (hAncDeg v.1 v.2).symm) with
              | Sum.inl e => (eAss.symm (assign, aAnc)) e | Sum.inr b => x b) :=
          Finset.prod_congr rfl fun v _ => by dsimp only [Nout]; rw [dif_pos v.2]
        rw [heq1]
        exact G.eval_anc_prod K numVerts numIntEdges eE deg wire isAnchor outExtDeg hAncDeg
          ancPortAt hAncPortAt_bij hAncWireExt hAncWireInt x assign aAnc
      rw [hanc]
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_ite_eq' Finset.univ aTarget binF, if_pos (Finset.mem_univ aTarget)]
    dsimp only [binF]
    have hfactor : ∀ (v : { v : Fin numVerts // isAnchor v = false }),
        Nout.table v.1 (fun p => match wire v.1 p with
          | Sum.inl e => (eAss.symm (assign, aTarget)) e | Sum.inr b => x b) =
        ∏ i : Fin (binMembers v.1).length, evalOcc assign ((binMembers v.1)[i]) := by
      intro v
      have hna : ¬ isAnchor v.1 = true := by rw [v.2]; decide
      have hsel : (fun p : Fin (deg v.1) =>
          match wire v.1 p with
          | Sum.inl e => (eAss.symm (assign, aTarget)) e | Sum.inr b => x b) =
          (fun p : Fin (deg v.1) => Sum.elim (eAss.symm (assign, aTarget)) x (wire v.1 p)) := by
        funext p; cases wire v.1 p <;> rfl
      rw [hsel]
      dsimp only [Nout]
      rw [dif_neg hna]
      exact hBinFactor assign v.1 v.2
    simp_rw [hfactor]
    rw [← Fintype.prod_sigma (f := fun vi : Σ v : { v : Fin numVerts // isAnchor v = false },
      Fin (binMembers v.1).length => evalOcc assign ((binMembers vi.1.1)[vi.2]))]
    refine Fintype.prod_equiv binOf.symm _ _ fun vi => ?_
    have hvi : binOf (binOf.symm vi) = vi := binOf.apply_symm_apply vi
    have hget : ∀ (vi₁ vi₂ : Σ v : { v : Fin numVerts // isAnchor v = false },
        Fin (binMembers v.1).length), vi₁ = vi₂ →
        (binMembers vi₁.1.1)[vi₁.2] = (binMembers vi₂.1.1)[vi₂.2] := by rintro _ _ rfl; rfl
    exact congrArg (evalOcc assign) ((hget _ _ hvi).symm.trans (hBinOf_mem (binOf.symm vi)))
  rw [hevalN, Finset.sum_mul]
  exact Finset.sum_congr rfl fun assign _ => G.eval_recombine K table x assign

private noncomputable def numVerts : ℕ := Fintype.card G.OutV
private noncomputable def numIntEdges : ℕ := Fintype.card G.OutE
private noncomputable def eV : G.OutV ≃ Fin G.numVerts := Fintype.equivFin G.OutV
private noncomputable def eE : G.OutE ≃ Fin G.numIntEdges := Fintype.equivFin G.OutE
private noncomputable def hostOf (v : Fin G.numVerts) : Fin G.numHost := G.hostOfRaw (G.eV.symm v)
private noncomputable def locIdx (v : Fin G.numVerts) : Fin (100 * G.C.D) := G.locIdxRaw (G.eV.symm v)

private noncomputable def isAnchor (v : Fin G.numVerts) : Bool :=
  match G.eV.symm v with
  | Sum.inl _ => false
  | Sum.inr _ => true

private noncomputable def outExtDeg (v : Fin G.numVerts) : ℕ :=
  match G.eV.symm v with
  | Sum.inl _ => 0
  | Sum.inr a => (G.ancPortSet a.1).card

private noncomputable def ancPortFin (a : G.AncVert) : Fin (G.ancPortSet a.1).card ≃
    { p : G.AncPort // p ∈ G.ancPortSet a.1 } :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (G.ancPortSet a.1))).symm

private noncomputable def extWireInit (v : Fin G.numVerts) (q : Fin (G.outExtDeg v)) : Fin G.C.nExt :=
  match h : G.eV.symm v with
  | Sum.inl _ => Fin.elim0 (q.cast (by dsimp [outExtDeg]; rw [h]))
  | Sum.inr a => G.ancBit (G.ancPortFin a (q.cast (by dsimp [outExtDeg]; rw [h]))).1

private lemma extWireInit_inr (v : Fin G.numVerts) (a : G.AncVert) (hv : G.eV.symm v = Sum.inr a)
    (q : Fin (G.outExtDeg v)) :
    G.extWireInit v q = G.ancBit (G.ancPortFin a (q.cast (by dsimp [outExtDeg]; rw [hv]))).1 := by
  dsimp only [extWireInit]
  split
  · rename_i hbad; rw [hv] at hbad; cases hbad
  · rename_i a' h'; have hae : a' = a := Sum.inr.inj (h'.symm.trans hv); subst hae; rfl

private lemma extWireInit_inj (v₁ : Fin G.numVerts) (p₁ : Fin (G.outExtDeg v₁))
    (v₂ : Fin G.numVerts) (p₂ : Fin (G.outExtDeg v₂))
    (heq : G.extWireInit v₁ p₁ = G.extWireInit v₂ p₂) :
    (⟨v₁, p₁⟩ : Σ v, Fin (G.outExtDeg v)) = ⟨v₂, p₂⟩ := by
  cases hv1 : G.eV.symm v₁ with
  | inl _ => exact Fin.elim0 (p₁.cast (by dsimp [outExtDeg]; rw [hv1]))
  | inr a₁ =>
    cases hv2 : G.eV.symm v₂ with
    | inl _ => exact Fin.elim0 (p₂.cast (by dsimp [outExtDeg]; rw [hv2]))
    | inr a₂ =>
      rw [G.extWireInit_inr v₁ a₁ hv1 p₁, G.extWireInit_inr v₂ a₂ hv2 p₂] at heq
      have hp := G.ancBit_injective heq
      have hm1 := (G.ancPortFin a₁ (p₁.cast (by dsimp [outExtDeg]; rw [hv1]))).2
      have hm2 := (G.ancPortFin a₂ (p₂.cast (by dsimp [outExtDeg]; rw [hv2]))).2
      have ha1 : G.ancCol _ = a₁.1 := (Finset.mem_filter.mp hm1).2
      have ha2 : G.ancCol _ = a₂.1 := (Finset.mem_filter.mp hm2).2
      have ha_eq : a₁ = a₂ := Subtype.ext (by rw [← ha1, hp, ha2])
      subst ha_eq
      have hv_eq : v₁ = v₂ := G.eV.symm.injective (hv1.trans hv2.symm)
      subst hv_eq
      have hq := (G.ancPortFin a₁).injective (Subtype.ext hp)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hq)))

private noncomputable def ep1 (e : Fin G.numIntEdges) : Fin G.numVerts := G.eV (G.ep1Raw (G.eE.symm e))
private noncomputable def ep2 (e : Fin G.numIntEdges) : Fin G.numVerts := G.eV (G.ep2Raw (G.eE.symm e))

private lemma hostOf_locIdx_inj (v w : Fin G.numVerts)
    (hh : G.hostOf v = G.hostOf w) (hl : G.locIdx v = G.locIdx w) : v = w :=
  G.eV.symm.injective (G.hostOfRaw_locIdxRaw_inj _ _ hh hl)

private lemma ep_noLoop (e : Fin G.numIntEdges) : G.ep1 e ≠ G.ep2 e :=
  fun h => G.epRaw_noLoop (G.eE.symm e) (G.eV.injective h)

private lemma ep_adj (e : Fin G.numIntEdges) :
    G.hostOf (G.ep1 e) = G.hostOf (G.ep2 e) ∨
    G.adj (G.hostOf (G.ep1 e)) (G.hostOf (G.ep2 e)) = true := by
  dsimp only [hostOf, ep1, ep2]
  rw [G.eV.symm_apply_apply, G.eV.symm_apply_apply]
  exact G.epRaw_adj (G.eE.symm e)

private noncomputable def incEquiv (v : Fin G.numVerts) :
    { e : Fin G.numIntEdges // G.ep1 e = v ∨ G.ep2 e = v } ≃
      { e : G.OutE // G.ep1Raw e = G.eV.symm v ∨ G.ep2Raw e = G.eV.symm v } where
  toFun := fun ⟨e, he⟩ => ⟨G.eE.symm e, he.imp
    (fun h => by dsimp only [ep1] at h; rw [← h, G.eV.symm_apply_apply])
    (fun h => by dsimp only [ep2] at h; rw [← h, G.eV.symm_apply_apply])⟩
  invFun := fun ⟨e, he⟩ => ⟨G.eE e, he.imp
    (fun h => by dsimp only [ep1]; rw [G.eE.symm_apply_apply, h, G.eV.apply_symm_apply])
    (fun h => by dsimp only [ep2]; rw [G.eE.symm_apply_apply, h, G.eV.apply_symm_apply])⟩
  left_inv := fun ⟨e, _⟩ => Subtype.ext (G.eE.apply_symm_apply e)
  right_inv := fun ⟨e, _⟩ => Subtype.ext (G.eE.symm_apply_apply e)

private lemma outExtDeg_nonAnc (v : Fin G.numVerts) (hv : G.isAnchor v = false) :
    G.outExtDeg v = 0 := by
  dsimp only [isAnchor, outExtDeg] at hv ⊢
  cases h : G.eV.symm v with
  | inl _ => rfl
  | inr _ => rw [h] at hv; cases hv

private noncomputable def binMembers (v : Fin G.numVerts) : List G.C.InOcc :=
  match G.eV.symm v with
  | Sum.inl b => (G.colBins b.1)[b.2]
  | Sum.inr _ => []

private noncomputable def binVertEquiv : G.BinVert ≃ { v : Fin G.numVerts // G.isAnchor v = false } where
  toFun b := ⟨G.eV (Sum.inl b), by dsimp only [isAnchor]; rw [G.eV.symm_apply_apply]⟩
  invFun v := match h : G.eV.symm v.1 with
    | Sum.inl b => b
    | Sum.inr _ => False.elim (by have := v.2; dsimp only [isAnchor] at this; rw [h] at this; cases this)
  left_inv b := by
    dsimp only; split <;> rename_i h
    · rw [G.eV.symm_apply_apply] at h; exact (Sum.inl.inj h).symm
    · exfalso; rw [G.eV.symm_apply_apply] at h; cases h
  right_inv v := by
    apply Subtype.ext; dsimp only
    split <;> rename_i h
    · rw [← h, G.eV.apply_symm_apply]
    · exfalso; have := v.2; dsimp only [isAnchor] at this; rw [h] at this; cases this

private lemma binMembers_eq (b : G.BinVert) :
    G.binMembers (G.binVertEquiv b).1 = (G.colBins b.1)[b.2] := by
  have hbe : (G.binVertEquiv b).1 = G.eV (Sum.inl b) := rfl
  rw [hbe]; dsimp only [binMembers]; rw [G.eV.symm_apply_apply]

private lemma binVertEquiv_symm_eq (v : Fin G.numVerts) (hv : G.isAnchor v = false) :
    G.eV.symm v = Sum.inl (G.binVertEquiv.symm ⟨v, hv⟩) := by
  have h1 := congrArg Subtype.val (G.binVertEquiv.apply_symm_apply ⟨v, hv⟩)
  change G.eV (Sum.inl (G.binVertEquiv.symm ⟨v, hv⟩)) = v at h1
  exact (congrArg G.eV.symm h1).symm.trans (G.eV.symm_apply_apply _)

private lemma binMembers_symm_eq (v : Fin G.numVerts) (hv : G.isAnchor v = false) :
    G.binMembers v = (G.colBins (G.binVertEquiv.symm ⟨v, hv⟩).1)[(G.binVertEquiv.symm ⟨v, hv⟩).2] := by
  dsimp only [binMembers]; rw [G.binVertEquiv_symm_eq v hv]

private noncomputable def binOf : G.ConnOcc ≃
    Σ v : { v : Fin G.numVerts // G.isAnchor v = false }, Fin (G.binMembers v.1).length where
  toFun o :=
    ⟨G.binVertEquiv (G.occToBin o).1,
     (G.occToBin o).2.cast (congrArg List.length (G.binMembers_eq (G.occToBin o).1).symm)⟩
  invFun vi :=
    G.occToBin.symm ⟨G.binVertEquiv.symm vi.1,
      vi.2.cast (congrArg List.length (G.binMembers_symm_eq vi.1.1 vi.1.2))⟩
  left_inv o := by
    apply G.occToBin.injective
    rw [G.occToBin.apply_symm_apply]
    have h1 : G.binVertEquiv.symm (G.binVertEquiv (G.occToBin o).1) = (G.occToBin o).1 :=
      G.binVertEquiv.symm_apply_apply _
    exact Sigma.ext h1 (by
      have : ∀ (b₁ b₂ : G.BinVert) (hb : b₁ = b₂)
          (k₁ : Fin ((G.colBins b₁.1)[b₁.2]).length)
          (k₂ : Fin ((G.colBins b₂.1)[b₂.2]).length),
          k₁.1 = k₂.1 → HEq k₁ k₂ := by rintro _ _ rfl _ _ h; exact heq_of_eq (Fin.ext h)
      exact this _ _ h1 _ _ rfl)
  right_inv := fun ⟨v, i⟩ => by
    have h1 : G.binVertEquiv (G.binVertEquiv.symm v) = v := G.binVertEquiv.apply_symm_apply v
    have hfst : (G.occToBin (G.occToBin.symm ⟨G.binVertEquiv.symm v,
        i.cast (congrArg List.length (G.binMembers_symm_eq v.1 v.2))⟩)).1 = G.binVertEquiv.symm v := by
      rw [G.occToBin.apply_symm_apply]
    have hv_eq : G.binVertEquiv (G.occToBin (G.occToBin.symm ⟨G.binVertEquiv.symm v,
        i.cast (congrArg List.length (G.binMembers_symm_eq v.1 v.2))⟩)).1 = v := by
      rw [hfst, h1]
    refine Sigma.ext hv_eq ?_
    have hval : ((G.occToBin (G.occToBin.symm ⟨G.binVertEquiv.symm v,
        i.cast (congrArg List.length (G.binMembers_symm_eq v.1 v.2))⟩)).2.cast
        (congrArg List.length (G.binMembers_eq _).symm)).1 = i.1 := by
      rw [Fin.val_cast, G.occToBin.apply_symm_apply]; rfl
    have : ∀ (v₁ v₂ : { v : Fin G.numVerts // G.isAnchor v = false }) (hv : v₁ = v₂)
        (k₁ : Fin (G.binMembers v₁.1).length) (k₂ : Fin (G.binMembers v₂.1).length),
        k₁.1 = k₂.1 → HEq k₁ k₂ := by rintro _ _ rfl _ _ h; exact heq_of_eq (Fin.ext h)
    exact this _ _ hv_eq _ _ hval

private lemma binOf_mem (o : G.ConnOcc) :
    (G.binMembers (G.binOf o).1.1)[(G.binOf o).2] = o.1 := by
  set b := (G.occToBin o).1
  set i := (G.occToBin o).2
  have hcast : ∀ (L₁ L₂ : List G.C.InOcc) (h : L₁ = L₂) (j : Fin L₁.length),
      L₂[j.cast (congrArg List.length h)] = L₁[j] := by rintro _ _ rfl _; rfl
  exact (hcast ((G.colBins b.1)[b.2]) (G.binMembers (G.binVertEquiv b).1)
    (G.binMembers_eq b).symm i).trans (G.occToBin_spec o)

private lemma binOf_colKey (o : G.ConnOcc) :
    let hv : Fin (2 * G.C.H) := ⟨o.1.1.1, by omega⟩
    let g := hiBits G.C.hϱμ o.1.2.2
    let i := loBits G.C.hϱμ o.1.2.2
    G.hostColKey (G.hostOf (G.binOf o).1.1) = (hv, g, G.colDep hv g i, G.colPref hv g i) := by
  have hbe : (G.binOf o).1.1 = G.eV (Sum.inl (G.occToBin o).1) := rfl
  rw [hbe]; dsimp only [hostOf]; rw [G.eV.symm_apply_apply]
  dsimp only [hostOfRaw]; rw [G.occToBin_col o]
  dsimp only [nonAncCol]; rw [G.hostColKey_colIdxOf]; rfl

private lemma isAnchor_host_unique (v w : Fin G.numVerts)
    (ha : G.isAnchor v = true) (hh : G.hostOf v = G.hostOf w) : v = w := by
  cases hv : G.eV.symm v with
  | inl _ => dsimp only [isAnchor] at ha; rw [hv] at ha; cases ha
  | inr a₁ =>
    cases hw : G.eV.symm w with
    | inr a₂ =>
      dsimp only [hostOf] at hh; rw [hv, hw] at hh; dsimp only [hostOfRaw] at hh
      exact G.eV.symm.injective (hv.trans ((congrArg Sum.inr (Subtype.ext hh)).trans hw.symm))
    | inl b₂ =>
      exfalso
      dsimp only [hostOf] at hh; rw [hv, hw] at hh; dsimp only [hostOfRaw] at hh
      have hge : G.C.H ≤ (G.hostColKey a₁.1).1.1 := by
        by_contra hlt
        have hemp := G.ancPortSet_empty_of_lt a₁.1 (not_le.mp hlt)
        have hpos := a₁.2; rw [hemp, Finset.card_empty] at hpos; omega
      have hlen : (G.colBins b₂.1).length = 0 := by
        rw [← hh, G.colBins_empty_of_ge a₁.1 hge]; rfl
      have := b₂.2.2; omega

private lemma hostOf_card_le (h : Fin G.numHost) :
    (Finset.univ.filter fun v : Fin G.numVerts => G.hostOf v = h).card ≤ 100 * G.C.D := by
  have hinj : Set.InjOn G.locIdx
      (Finset.univ.filter fun v : Fin G.numVerts => G.hostOf v = h : Finset (Fin G.numVerts)) := by
    intro v₁ h1 v₂ h2 hloc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact G.hostOf_locIdx_inj v₁ v₂ (h1.trans h2.symm) hloc
  calc (Finset.univ.filter fun v => G.hostOf v = h).card
      ≤ (Finset.univ : Finset (Fin (100 * G.C.D))).card :=
        Finset.card_le_card_of_injOn G.locIdx (fun _ _ => Finset.mem_univ _) hinj
    _ = 100 * G.C.D := Finset.card_fin _

private lemma binMembers_anc_nil (v : Fin G.numVerts) (ha : G.isAnchor v = true) :
    G.binMembers v = [] := by
  dsimp only [binMembers, isAnchor] at ha ⊢
  cases hv : G.eV.symm v with
  | inl _ => rw [hv] at ha; cases ha
  | inr _ => rfl

private lemma binMembers_nonAnc_len (v : Fin G.numVerts) (hv : G.isAnchor v = false) :
    1 ≤ (G.binMembers v).length ∧ (G.binMembers v).length ≤ G.C.M_bin := by
  dsimp only [binMembers, isAnchor] at hv ⊢
  cases hvs : G.eV.symm v with
  | inr _ => rw [hvs] at hv; cases hv
  | inl b => exact (G.colBins_props b.1).2.1 _ (List.getElem_mem b.2.2)

private lemma outExtDeg_anc_le (v : Fin G.numVerts) (ha : G.isAnchor v = true) :
    G.outExtDeg v ≤ 12 * G.C.T := by
  cases hv : G.eV.symm v with
  | inl _ => dsimp only [isAnchor] at ha; rw [hv] at ha; cases ha
  | inr a =>
    have hout : G.outExtDeg v = (G.ancPortSet a.1).card := by dsimp only [outExtDeg]; rw [hv]
    rw [hout]; exact G.ancPortSet_card_le a.1

private abbrev ListPortType (L : List G.C.InOcc) : Type :=
  Σ (i : Fin L.length),
    let o := L[i]
    Fin (G.C.extDeg o.1 o.2.1 o.2.2) ⊕
    (Σ' (e : Fin G.C.E) (_ : G.C.src e = ⟨o.1, o.2.1⟩), Fin (G.C.width e o.2.2)) ⊕
    (Σ' (e : Fin G.C.E) (_ : G.C.dst e = ⟨o.1, o.2.1⟩),
      Fin (G.C.width e (xorVec o.2.2 (G.C.shift e))))

private def listPortEquiv {L₁ L₂ : List G.C.InOcc} (h : L₁ = L₂) :
    G.ListPortType L₁ ≃ G.ListPortType L₂ := by
  subst h; exact Equiv.refl _

private noncomputable def binPortEquivOf
    (deg : Fin G.numVerts → ℕ)
    (portEdge : ∀ v : Fin G.numVerts,
      Fin (deg v) ≃ Fin (G.outExtDeg v) ⊕ { e : Fin G.numIntEdges // G.ep1 e = v ∨ G.ep2 e = v })
    (v : Fin G.numVerts) (hv : G.isAnchor v = false) :
    Fin (deg v) ≃ G.ListPortType (G.binMembers v) :=
  let b := G.binVertEquiv.symm ⟨v, hv⟩
  let hb : G.eV.symm v = Sum.inl b := G.binVertEquiv_symm_eq v hv
  let hbm : G.binMembers v = (G.colBins b.1)[b.2] := G.binMembers_symm_eq v hv
  let hout0 : G.outExtDeg v = 0 := G.outExtDeg_nonAnc v hv
  let e0 : Fin (G.outExtDeg v) ⊕ { e : Fin G.numIntEdges // G.ep1 e = v ∨ G.ep2 e = v } ≃
      { e : Fin G.numIntEdges // G.ep1 e = v ∨ G.ep2 e = v } :=
    { toFun := fun s => match s with
        | Sum.inl q => Fin.elim0 (q.cast hout0)
        | Sum.inr e => e
      invFun := Sum.inr
      left_inv := fun s => match s with
        | Sum.inl q => Fin.elim0 (q.cast hout0)
        | Sum.inr _ => rfl
      right_inv := fun _ => rfl }
  let e1 : { e : G.OutE // G.ep1Raw e = G.eV.symm v ∨ G.ep2Raw e = G.eV.symm v } ≃
      { e : G.OutE // G.ep1Raw e = Sum.inl b ∨ G.ep2Raw e = Sum.inl b } :=
    Equiv.subtypeEquivRight (fun _ => by rw [hb])
  ((portEdge v).trans e0).trans
    (((G.incEquiv v).trans e1).trans ((G.binIncEquiv b).trans (G.listPortEquiv hbm.symm)))

private lemma host_deg_sum_le
    (deg : Fin G.numVerts → ℕ)
    (hDegBin : ∀ (v : Fin G.numVerts) (b : G.BinVert), G.eV.symm v = Sum.inl b →
      deg v = binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins b.1)[b.2]))
    (hDegAnc : ∀ (v : Fin G.numVerts) (a : G.AncVert), G.eV.symm v = Sum.inr a →
      deg v = 2 * G.outExtDeg v)
    (h : Fin G.numHost) :
    (∑ v ∈ Finset.univ.filter fun v : Fin G.numVerts => G.hostOf v = h, deg v) ≤
      100 * G.C.D * G.C.T := by
  by_cases hlt : (G.hostColKey h).1.1 < G.C.H
  · have hfilt : (Finset.univ.filter fun v => G.hostOf v = h) =
        Finset.univ.image (fun i : Fin (G.colBins h).length => G.eV (Sum.inl ⟨h, i⟩)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        cases hvs : G.eV.symm v with
        | inl b =>
          dsimp only [hostOf] at hv; rw [hvs] at hv; dsimp only [hostOfRaw] at hv
          rcases b with ⟨u, i⟩; dsimp only at hv; subst hv
          exact ⟨i, by rw [← hvs, G.eV.apply_symm_apply]⟩
        | inr a =>
          exfalso
          dsimp only [hostOf] at hv; rw [hvs] at hv; dsimp only [hostOfRaw] at hv
          have hemp := G.ancPortSet_empty_of_lt h hlt
          have hpos := a.2; rw [hv, hemp, Finset.card_empty] at hpos; omega
      · rintro ⟨i, rfl⟩; dsimp only [hostOf, hostOfRaw]; rw [G.eV.symm_apply_apply]
    rw [hfilt, Finset.sum_image (fun i₁ _ i₂ _ heq =>
      eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (G.eV.injective heq))).2)]
    have hdeg_i : ∀ i : Fin (G.colBins h).length,
        deg (G.eV (Sum.inl ⟨h, i⟩)) =
          binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins h)[i]) := fun i =>
      hDegBin (G.eV (Sum.inl ⟨h, i⟩)) ⟨h, i⟩ (G.eV.symm_apply_apply _)
    simp_rw [hdeg_i]
    have hof : List.ofFn (fun i : Fin (G.colBins h).length =>
        binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins h)[i])) =
        (G.colBins h).map (binWeight fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) := by
      apply List.ext_getElem (by simp); intro n h1 h2; simp
    rw [← List.sum_ofFn, hof]
    have hle := (G.colBins_props h).2.2.2.1
    nlinarith
  · by_cases hpos : 0 < (G.ancPortSet h).card
    · let a : G.AncVert := ⟨h, hpos⟩
      have hfilt : (Finset.univ.filter fun v => G.hostOf v = h) = {G.eV (Sum.inr a)} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hv
          cases hvs : G.eV.symm v with
          | inl b =>
            exfalso
            dsimp only [hostOf] at hv; rw [hvs] at hv; dsimp only [hostOfRaw] at hv
            have hlen : (G.colBins b.1).length = 0 := by
              rw [hv, G.colBins_empty_of_ge h (not_lt.mp hlt)]; rfl
            have := b.2.2; omega
          | inr a' =>
            dsimp only [hostOf] at hv; rw [hvs] at hv; dsimp only [hostOfRaw] at hv
            have ha_eq : a' = a := Subtype.ext hv
            subst ha_eq; rw [← hvs, G.eV.apply_symm_apply]
        · rintro rfl; dsimp only [hostOf, hostOfRaw]; rw [G.eV.symm_apply_apply]
      rw [hfilt, Finset.sum_singleton, hDegAnc (G.eV (Sum.inr a)) a (G.eV.symm_apply_apply _)]
      have hout : G.outExtDeg (G.eV (Sum.inr a)) = (G.ancPortSet h).card := by
        dsimp only [outExtDeg]; rw [G.eV.symm_apply_apply]
      rw [hout]
      have hcard := G.ancPortSet_card_le h
      have hD := G.C.hD
      nlinarith
    · have hfilt : (Finset.univ.filter fun v => G.hostOf v = h) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hv
        cases hvs : G.eV.symm v with
        | inl b =>
          dsimp only [hostOf] at hv; rw [hvs] at hv; dsimp only [hostOfRaw] at hv
          have hlen : (G.colBins b.1).length = 0 := by
            rw [hv, G.colBins_empty_of_ge h (not_lt.mp hlt)]; rfl
          have := b.2.2; omega
        | inr a' =>
          dsimp only [hostOf] at hv; rw [hvs] at hv; dsimp only [hostOfRaw] at hv
          have := a'.2; rw [hv] at this; exact hpos this
      rw [hfilt, Finset.sum_empty]; exact Nat.zero_le _

private lemma bin_factor_step
    (K : Type) [Field K]
    (table : ∀ (h : Fin G.C.H) (s : Fin (G.C.numSlots h)) (x : Fin G.C.μ → Bool),
      (Fin (G.C.extDeg h s x) → Bool) →
      ((e : Fin G.C.E) → G.C.src e = ⟨h, s⟩ → Fin (G.C.width e x) → Bool) →
      ((e : Fin G.C.E) → G.C.dst e = ⟨h, s⟩ → Fin (G.C.width e (xorVec x (G.C.shift e))) → Bool) → K)
    (x : Fin G.C.nExt → Bool)
    (assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool)
    (b : G.BinVert) (L : List G.C.InOcc) (hL : L = (G.colBins b.1)[b.2])
    (f : G.ListPortType L → Fin G.numIntEdges ⊕ Fin G.C.nExt)
    (hf : ∀ p : G.BinPortType b, f (G.listPortEquiv hL.symm p) = Sum.inl (G.eE (G.binPortToEdge b p).1)) :
    (∏ i : Fin L.length,
      let o := L[i]
      let rd := fun p =>
        Sum.elim ((G.assEquiv G.numIntEdges G.eE).symm (assign, fun p => x (G.ancBit p))) x (f ⟨i, p⟩)
      table o.1 o.2.1 o.2.2
        (fun p => rd (Sum.inl p))
        (fun e he k => rd (Sum.inr (Sum.inl ⟨e, he, k⟩)))
        (fun e he k => rd (Sum.inr (Sum.inr ⟨e, he, k⟩)))) =
    ∏ i : Fin L.length,
      let o := L[i]
      table o.1 o.2.1 o.2.2
        (fun p => x (G.C.extWire o.1 o.2.1 o.2.2 p))
        (fun e _ k => assign e o.2.2 k)
        (fun e _ k => assign e (xorVec o.2.2 (G.C.shift e)) k) := by
  subst hL
  apply Finset.prod_congr rfl; intro i _
  dsimp only
  congr 1
  · funext q
    have h1 := hf ⟨i, Sum.inl q⟩
    dsimp only [listPortEquiv, Equiv.refl_apply, binPortToEdge] at h1
    rw [h1, Sum.elim_inl, G.assEquiv_symm_inr]; rfl
  · funext e he k
    have h1 := hf ⟨i, Sum.inr (Sum.inl ⟨e, he, k⟩)⟩
    dsimp only [listPortEquiv, Equiv.refl_apply, binPortToEdge] at h1
    rw [h1, Sum.elim_inl, G.assEquiv_symm_inl]
  · funext e he k
    have h1 := hf ⟨i, Sum.inr (Sum.inr ⟨e, he, k⟩)⟩
    dsimp only [listPortEquiv, Equiv.refl_apply, binPortToEdge] at h1
    rw [h1, Sum.elim_inl, G.assEquiv_symm_inl]

private lemma build_bundled_network
    (K : Type) [Field K]
    (numCols : ℕ) (col : Fin G.numHost → Fin numCols)
    (hCol : ∀ u v, u ≠ v →
      (Nat.rec (fun u v => u = v)
        (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ G.adj w v = true) 2 u v) →
      col u ≠ col v) :
    ∃ (numVerts numIntEdges : ℕ)
      (deg : Fin numVerts → ℕ)
      (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin G.C.nExt)
      (hInt : ∀ e : Fin numIntEdges,
        (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
      (hIntPos : ∀ e : Fin numIntEdges,
        1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e).card)
      (hExt : ∀ b : Fin G.C.nExt,
        (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
      (hostOf : Fin numVerts → Fin G.numHost)
      (locIdx : Fin numVerts → Fin (100 * G.C.D))
      (isAnchor : Fin numVerts → Bool)
      (outExtDeg : Fin numVerts → ℕ)
      (inBundleW : Fin numVerts → Fin numVerts → ℕ)
      (hAncDeg : ∀ v : Fin numVerts, isAnchor v = true → deg v = 2 * outExtDeg v),
      (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) ∧
      (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) ∧
      (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) ∧
      (∀ v, isAnchor v = false → outExtDeg v = 0) ∧
      (∀ u v, inBundleW u v = inBundleW v u) ∧
      (∀ u, inBundleW u u = 0) ∧
      (∀ u v, 0 < inBundleW u v →
        hostOf u = hostOf v ∨ G.adj (hostOf u) (hostOf v) = true) ∧
      (∀ v, deg v = outExtDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
      (∀ v (p : Fin (deg v)), p.1 < outExtDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
      (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
        ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
          pv.1 = outExtDeg v +
            (∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * (100 * G.C.D) + (locIdx u').1 <
              (col (hostOf u)).1 * (100 * G.C.D) + (locIdx u).1),
              inBundleW v u') + j ∧
          pu.1 = outExtDeg u +
            (∑ v' ∈ Finset.univ.filter (fun v' =>
              (col (hostOf v')).1 * (100 * G.C.D) + (locIdx v').1 <
              (col (hostOf v)).1 * (100 * G.C.D) + (locIdx v).1),
              inBundleW u v') + j ∧
          wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
      (∀ v₁ p₁ v₂ p₂ e,
        wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
        hostOf v₁ = hostOf v₂ ∨ G.adj (hostOf v₁) (hostOf v₂) = true) ∧
      (Finset.univ.image hostOf).card ≤ G.C.W / (G.C.D * G.C.T) ∧
      (∀ h : Fin G.numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * G.C.D) ∧
      (∀ h : Fin G.numHost,
        (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * G.C.D * G.C.T) ∧
      (∑ v : Fin numVerts, (deg v) ^ 2) ≤ G.C.W * G.C.T ∧
      (∀ v : Fin numVerts, isAnchor v = true → outExtDeg v ≤ 12 * G.C.T) ∧
      ∃ (binMembers : Fin numVerts → List G.C.InOcc)
        (binOf : G.ConnOcc ≃
          Σ v : { v : Fin numVerts // isAnchor v = false }, Fin (binMembers v.1).length)
        (binPortEquiv : ∀ (v : Fin numVerts), isAnchor v = false →
          Fin (deg v) ≃
            Σ (i : Fin (binMembers v).length),
              let o := (binMembers v)[i]
              Fin (G.C.extDeg o.1 o.2.1 o.2.2) ⊕
              (Σ' (e : Fin G.C.E) (_ : G.C.src e = ⟨o.1, o.2.1⟩), Fin (G.C.width e o.2.2)) ⊕
              (Σ' (e : Fin G.C.E) (_ : G.C.dst e = ⟨o.1, o.2.1⟩),
                Fin (G.C.width e (xorVec o.2.2 (G.C.shift e))))),
        (∀ v, isAnchor v = true → binMembers v = []) ∧
        (∀ v, isAnchor v = false →
          1 ≤ (binMembers v).length ∧ (binMembers v).length ≤ G.C.M_bin) ∧
        (∀ o : G.ConnOcc, (binMembers (binOf o).1.1)[(binOf o).2] = o.1) ∧
        (∀ o : G.ConnOcc,
          let hv : Fin (2 * G.C.H) := ⟨o.1.1.1, by omega⟩
          let g := hiBits G.C.hϱμ o.1.2.2
          let i := loBits G.C.hϱμ o.1.2.2
          G.hostColKey (hostOf (binOf o).1.1) = (hv, g, G.colDep hv g i, G.colPref hv g i)) ∧
        ∀ (table : ∀ (h : Fin G.C.H) (s : Fin (G.C.numSlots h)) (x : Fin G.C.μ → Bool),
            (Fin (G.C.extDeg h s x) → Bool) →
            ((e : Fin G.C.E) → G.C.src e = ⟨h, s⟩ → Fin (G.C.width e x) → Bool) →
            ((e : Fin G.C.E) → G.C.dst e = ⟨h, s⟩ → Fin (G.C.width e (xorVec x (G.C.shift e))) → Bool) → K),
          let Nout : TensorNet K G.C.nExt :=
            { numVerts := numVerts
              numIntEdges := numIntEdges
              deg := deg
              wire := wire
              int_deg_le_two := hInt
              ext_deg_le_one := hExt
              table := fun v y =>
                if ha : isAnchor v = true then
                  relayIdTab K (outExtDeg v) (fun q => y (q.cast (hAncDeg v ha).symm))
                else
                  ∏ i : Fin (binMembers v).length,
                    let o := (binMembers v)[i]
                    let rd := fun p =>
                      y ((binPortEquiv v (Bool.eq_false_iff.mpr ha)).symm ⟨i, p⟩)
                    table o.1 o.2.1 o.2.2
                      (fun p => rd (Sum.inl p))
                      (fun e he b => rd (Sum.inr (Sum.inl ⟨e, he, b⟩)))
                      (fun e he b => rd (Sum.inr (Sum.inr ⟨e, he, b⟩))) }
          ∀ x : Fin G.C.nExt → Bool,
            Nout.eval x *
              (∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
                if h0 : G.C.intDeg h s bx = 0 then
                  table h s bx (fun p => x (G.C.extWire h s bx p))
                    (fun e he b => False.elim (by
                      have hle : G.C.width e bx ≤ G.C.intDeg h s bx :=
                        Nat.le_trans
                          (Finset.single_le_sum (f := fun e' : Fin G.C.E => G.C.width e' bx)
                            (fun _ _ => Nat.zero_le _)
                            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                          (Nat.le_add_right _ _)
                      have := b.2; omega))
                    (fun e he b => False.elim (by
                      have hle : G.C.width e (xorVec bx (G.C.shift e)) ≤ G.C.intDeg h s bx :=
                        Nat.le_trans
                          (Finset.single_le_sum
                            (f := fun e' : Fin G.C.E => G.C.width e' (xorVec bx (G.C.shift e')))
                            (fun _ _ => Nat.zero_le _)
                            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                          (Nat.le_add_left _ _)
                      have := b.2; omega))
                else 1) =
            ∑ assign : (e : Fin G.C.E) → (bx : Fin G.C.μ → Bool) → Fin (G.C.width e bx) → Bool,
              ∏ h : Fin G.C.H, ∏ s : Fin (G.C.numSlots h), ∏ bx : Fin G.C.μ → Bool,
                table h s bx (fun p => x (G.C.extWire h s bx p))
                  (fun e _ b => assign e bx b)
                  (fun e _ b => assign e (xorVec bx (G.C.shift e)) b) := by
  have hDist2 : ∀ h₁ h₂ : Fin G.numHost, h₁ ≠ h₂ →
      (G.adj h₁ h₂ = true ∨ ∃ h₀, G.adj h₁ h₀ = true ∧ G.adj h₀ h₂ = true) →
      col h₁ ≠ col h₂ := by
    intro h₁ h₂ hne hreach
    apply hCol h₁ h₂ hne
    rcases hreach with h1 | ⟨h₀, h1, h2⟩
    · exact Or.inl (Or.inr ⟨h₁, rfl, h1⟩)
    · exact Or.inr ⟨h₀, Or.inr ⟨h₁, rfl, h1⟩, h2⟩
  obtain ⟨deg, wire₀, inBundleW, portEdge,
      hInt₀, hIntPos₀, _hExt₀, hBW_symm, hBW_diag, hBW_adj, hDegEq, hExtPos₀,
      hBundle₀, hEdgeAdj₀, hWireExt₀, hWireInt₀⟩ :=
    canonicalBundle_of_edgeGraph G.numHost numCols (100 * G.C.D) G.C.nExt G.numVerts G.numIntEdges
      G.adj G.adj_symm col hDist2 G.hostOf G.locIdx G.hostOf_locIdx_inj G.outExtDeg G.extWireInit
      G.extWireInit_inj G.ep1 G.ep2 G.ep_noLoop G.ep_adj
  have hDegBin : ∀ (v : Fin G.numVerts) (b : G.BinVert), G.eV.symm v = Sum.inl b →
      deg v = binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins b.1)[b.2]) := by
    intro v b hb
    have hcard := Fintype.card_congr (portEdge v)
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_congr (G.incEquiv v)] at hcard
    have hout0 : G.outExtDeg v = 0 := by dsimp only [outExtDeg]; rw [hb]
    rw [hout0, zero_add] at hcard
    have hsub : { e : G.OutE // G.ep1Raw e = G.eV.symm v ∨ G.ep2Raw e = G.eV.symm v } ≃
        { e : G.OutE // G.ep1Raw e = Sum.inl b ∨ G.ep2Raw e = Sum.inl b } :=
      Equiv.subtypeEquivRight (fun _ => by rw [hb])
    rw [Fintype.card_congr (hsub.trans (G.binIncEquiv b)), G.binPortType_card b] at hcard
    exact hcard
  have hDegAnc : ∀ (v : Fin G.numVerts) (a : G.AncVert), G.eV.symm v = Sum.inr a →
      deg v = 2 * G.outExtDeg v := by
    intro v a ha
    have hcard := Fintype.card_congr (portEdge v)
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_congr (G.incEquiv v)] at hcard
    have hsub : { e : G.OutE // G.ep1Raw e = G.eV.symm v ∨ G.ep2Raw e = G.eV.symm v } ≃
        { e : G.OutE // G.ep1Raw e = Sum.inr a ∨ G.ep2Raw e = Sum.inr a } :=
      Equiv.subtypeEquivRight (fun _ => by rw [ha])
    rw [Fintype.card_congr (hsub.trans (G.ancIncEquiv a)), Fintype.card_coe] at hcard
    have hout : G.outExtDeg v = (G.ancPortSet a.1).card := by dsimp only [outExtDeg]; rw [ha]
    omega
  have hAncDeg : ∀ v : Fin G.numVerts, G.isAnchor v = true → deg v = 2 * G.outExtDeg v := by
    intro v ha
    cases hv : G.eV.symm v with
    | inl _ => dsimp only [isAnchor] at ha; rw [hv] at ha; cases ha
    | inr a => exact hDegAnc v a hv
  have hPortIntIsInr : ∀ (v : Fin G.numVerts) (p : Fin (deg v)), ¬ p.1 < G.outExtDeg v →
      ∃ e : { e : Fin G.numIntEdges // G.ep1 e = v ∨ G.ep2 e = v }, portEdge v p = Sum.inr e := by
    intro v p hge
    cases hpe : portEdge v p with
    | inr e => exact ⟨e, rfl⟩
    | inl q =>
      exfalso
      have hp : p = (portEdge v).symm (Sum.inl q) := ((portEdge v).eq_symm_apply).mpr hpe
      have hw : wire₀ v p = Sum.inr (G.extWireInit v q) := by rw [hp]; exact hWireExt₀ v q
      exact hge ((hExtPos₀ v p).mpr ⟨G.extWireInit v q, hw⟩)
  let ancPortAt (v : Fin G.numVerts) (ha : G.isAnchor v = true) (q : Fin (G.outExtDeg v)) : G.AncPort :=
    let pInt : Fin (deg v) := ⟨G.outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩
    match hpe : portEdge v pInt with
    | Sum.inl q' => False.elim (by
        have hp : pInt = (portEdge v).symm (Sum.inl q') :=
          ((portEdge v).eq_symm_apply).mpr hpe
        have hw : wire₀ v pInt = Sum.inr (G.extWireInit v q') := by rw [hp]; exact hWireExt₀ v q'
        have hlt := (hExtPos₀ v pInt).mpr ⟨G.extWireInit v q', hw⟩
        dsimp only [pInt] at hlt; omega)
    | Sum.inr ⟨e, he⟩ =>
      match he' : G.eE.symm e with
      | Sum.inl _ => False.elim (by
          cases hv : G.eV.symm v with
          | inl _ => dsimp only [isAnchor] at ha; rw [hv] at ha; cases ha
          | inr a =>
            rcases he with h1 | h2
            · dsimp only [ep1] at h1; rw [he'] at h1
              have := G.eV.injective (h1.trans (G.eV.apply_symm_apply v).symm)
              rw [hv] at this; cases this
            · dsimp only [ep2] at h2; rw [he'] at h2
              have := G.eV.injective (h2.trans (G.eV.apply_symm_apply v).symm)
              rw [hv] at this; cases this)
      | Sum.inr p => p
  have hAncIntWire₀ : ∀ (v : Fin G.numVerts) (ha : G.isAnchor v = true) (q : Fin (G.outExtDeg v)),
      wire₀ v ⟨G.outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩ =
        Sum.inl (G.eE (Sum.inr (ancPortAt v ha q))) := by
    intro v ha q
    let pInt : Fin (deg v) := ⟨G.outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩
    obtain ⟨⟨e, he⟩, hpe⟩ := hPortIntIsInr v pInt (by dsimp [pInt]; omega)
    have hwire : wire₀ v pInt = Sum.inl e := by
      have hp : pInt = (portEdge v).symm (Sum.inr ⟨e, he⟩) :=
        ((portEdge v).eq_symm_apply).mpr hpe
      rw [hp]; exact hWireInt₀ v e he
    have he_eq : G.eE (Sum.inr (ancPortAt v ha q)) = e := by
      dsimp only [ancPortAt]
      generalize_proofs _ _
      split
      · rename_i hpe'; rw [hpe] at hpe'; cases hpe'
      · rename_i e' he' hpe'
        rw [hpe] at hpe'; injection hpe' with hsub
        have hee : e = e' := congrArg Subtype.val hsub
        subst hee
        split
        · rename_i hbad; exfalso
          cases hv : G.eV.symm v with
          | inl _ => dsimp only [isAnchor] at ha; rw [hv] at ha; cases ha
          | inr a =>
            rcases he with h1 | h2
            · dsimp only [ep1] at h1; rw [hbad] at h1
              have := G.eV.injective (h1.trans (G.eV.apply_symm_apply v).symm)
              rw [hv] at this; cases this
            · dsimp only [ep2] at h2; rw [hbad] at h2
              have := G.eV.injective (h2.trans (G.eV.apply_symm_apply v).symm)
              rw [hv] at this; cases this
        · rename_i p hp; rw [← hp, G.eE.apply_symm_apply]
    rw [hwire, he_eq]
  have hAncPortAt_bij : Function.Bijective
      (fun vq : Σ v : { v : Fin G.numVerts // G.isAnchor v = true }, Fin (G.outExtDeg v.1) =>
        ancPortAt vq.1.1 vq.1.2 vq.2) := by
    constructor
    · rintro ⟨⟨v₁, ha₁⟩, q₁⟩ ⟨⟨v₂, ha₂⟩, q₂⟩ hp
      dsimp only at hp
      have hw1 := hAncIntWire₀ v₁ ha₁ q₁
      have hw2 := hAncIntWire₀ v₂ ha₂ q₂
      rw [hp] at hw1
      set p := ancPortAt v₂ ha₂ q₂
      set e := G.eE (Sum.inr p)
      have hinc : ∀ v (ha : G.isAnchor v = true) (q : Fin (G.outExtDeg v)),
          wire₀ v ⟨G.outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩ = Sum.inl e →
          G.eV.symm v = G.ep2Raw (Sum.inr p) := by
        intro v ha q hw
        let pInt : Fin (deg v) := ⟨G.outExtDeg v + q.1, by have := hAncDeg v ha; omega⟩
        obtain ⟨⟨e', he'⟩, hpe⟩ := hPortIntIsInr v pInt (by dsimp [pInt]; omega)
        have hw' : wire₀ v pInt = Sum.inl e' := by
          have hp' := ((portEdge v).eq_symm_apply).mpr hpe
          rw [hp']; exact hWireInt₀ v e' he'
        have hee : e' = e := Sum.inl.inj (hw'.symm.trans hw)
        subst hee
        rcases he' with h1 | h2
        · exfalso; dsimp only [ep1, e] at h1; rw [G.eE.symm_apply_apply] at h1
          have h1' := congrArg G.eV.symm h1; rw [G.eV.symm_apply_apply] at h1'
          dsimp only [isAnchor] at ha; rw [← h1'] at ha; cases ha
        · dsimp only [ep2, e] at h2; rw [G.eE.symm_apply_apply] at h2
          exact (congrArg G.eV.symm h2).symm.trans (G.eV.symm_apply_apply _)
      have hv_eq : v₁ = v₂ := G.eV.symm.injective ((hinc v₁ ha₁ q₁ hw1).trans (hinc v₂ ha₂ q₂ hw2).symm)
      subst hv_eq
      have hq1 : q₁.1 < G.outExtDeg v₁ := q₁.2
      have hq2 : q₂.1 < G.outExtDeg v₁ := q₂.2
      let pInt₁ : Fin (deg v₁) := ⟨G.outExtDeg v₁ + q₁.1, by have := hAncDeg v₁ ha₁; omega⟩
      let pInt₂ : Fin (deg v₁) := ⟨G.outExtDeg v₁ + q₂.1, by have := hAncDeg v₁ ha₁; omega⟩
      obtain ⟨⟨e₁, he₁⟩, hpe₁⟩ := hPortIntIsInr v₁ pInt₁ (by dsimp [pInt₁]; omega)
      obtain ⟨⟨e₂, he₂⟩, hpe₂⟩ := hPortIntIsInr v₁ pInt₂ (by dsimp [pInt₂]; omega)
      have he1 : e₁ = e := Sum.inl.inj (by
        have hp' := ((portEdge v₁).eq_symm_apply).mpr hpe₁
        change wire₀ v₁ pInt₁ = Sum.inl e at hw1
        rw [hp', hWireInt₀ v₁ e₁ he₁] at hw1; exact hw1)
      have he2 : e₂ = e := Sum.inl.inj (by
        have hp' := ((portEdge v₁).eq_symm_apply).mpr hpe₂
        change wire₀ v₁ pInt₂ = Sum.inl e at hw2
        rw [hp', hWireInt₀ v₁ e₂ he₂] at hw2; exact hw2)
      have hpe_eq : portEdge v₁ pInt₁ = portEdge v₁ pInt₂ := by
        rw [hpe₁, hpe₂]; congr 1; exact Subtype.ext (he1.trans he2.symm)
      have hval : G.outExtDeg v₁ + q₁.1 = G.outExtDeg v₁ + q₂.1 :=
        congrArg Fin.val ((portEdge v₁).injective hpe_eq)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · intro p
      let a : G.AncVert := ⟨G.ancCol p.1.1, Finset.card_pos.mpr ⟨p, by simp [ancPortSet]⟩⟩
      let v : Fin G.numVerts := G.eV (Sum.inr a)
      have ha : G.isAnchor v = true := by dsimp only [isAnchor, v]; rw [G.eV.symm_apply_apply]
      let e : Fin G.numIntEdges := G.eE (Sum.inr p)
      have he : G.ep1 e = v ∨ G.ep2 e = v := Or.inr (by
        dsimp only [ep2, e, v]; rw [G.eE.symm_apply_apply]; rfl)
      let pInt : Fin (deg v) := (portEdge v).symm (Sum.inr ⟨e, he⟩)
      have hw : wire₀ v pInt = Sum.inl e := hWireInt₀ v e he
      have hge : ¬ pInt.1 < G.outExtDeg v := by
        intro hlt
        rcases (hExtPos₀ v pInt).mp hlt with ⟨b, hb⟩
        rw [hw] at hb; cases hb
      have hdegv := hAncDeg v ha
      let q : Fin (G.outExtDeg v) := ⟨pInt.1 - G.outExtDeg v, by have := pInt.2; omega⟩
      have hpInt_eq : (⟨G.outExtDeg v + q.1, by omega⟩ : Fin (deg v)) = pInt :=
        Fin.ext (by dsimp only [q]; omega)
      refine ⟨⟨⟨v, ha⟩, q⟩, ?_⟩
      have hw' := hAncIntWire₀ v ha q
      rw [hpInt_eq, hw] at hw'
      exact Sum.inr.inj (G.eE.injective (Sum.inl.inj hw')).symm
  let wire (v : Fin G.numVerts) (p : Fin (deg v)) : Fin G.numIntEdges ⊕ Fin G.C.nExt :=
    if ha : G.isAnchor v = true then
      if hp : p.1 < G.outExtDeg v then
        Sum.inr (G.ancBit (ancPortAt v ha ⟨p.1, hp⟩))
      else wire₀ v p
    else wire₀ v p
  have hwire_inl : ∀ v p e, wire v p = Sum.inl e ↔ wire₀ v p = Sum.inl e := by
    intro v p e
    dsimp only [wire]
    split_ifs with ha hp
    · constructor
      · intro h; cases h
      · intro h; rcases (hExtPos₀ v p).mp hp with ⟨b, hb⟩; rw [h] at hb; cases hb
    · rfl
    · rfl
  have hwire_nonAnc : ∀ v, G.isAnchor v = false → ∀ p, wire v p = wire₀ v p := by
    intro v hv p; dsimp only [wire]; rw [dif_neg (by rw [hv]; decide)]
  have hInt : ∀ e : Fin G.numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2 := fun e => by
    have hfilt : (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e) =
        (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
          wire₀ vp.1 vp.2 = Sum.inl e) := by
      ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hwire_inl vp.1 vp.2 e
    rw [hfilt]; exact hInt₀ e
  have hIntPos : ∀ e : Fin G.numIntEdges,
      1 ≤ (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card := fun e => by
    have hfilt : (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e) =
        (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
          wire₀ vp.1 vp.2 = Sum.inl e) := by
      ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hwire_inl vp.1 vp.2 e
    rw [hfilt]; exact hIntPos₀ e
  have hwire_inr : ∀ v p b, wire v p = Sum.inr b →
      ∃ (ha : G.isAnchor v = true) (hp : p.1 < G.outExtDeg v),
        b = G.ancBit (ancPortAt v ha ⟨p.1, hp⟩) := by
    intro v p b hb
    dsimp only [wire] at hb
    split_ifs at hb with ha hp
    · exact ⟨ha, hp, (Sum.inr.inj hb).symm⟩
    · exfalso; exact hp ((hExtPos₀ v p).mpr ⟨b, hb⟩)
    · exfalso
      have h0 : G.outExtDeg v = 0 := G.outExtDeg_nonAnc v (Bool.eq_false_iff.mpr ha)
      have hlt := (hExtPos₀ v p).mpr ⟨b, hb⟩
      omega
  have hExt : ∀ b : Fin G.C.nExt,
      (Finset.univ.filter fun vp : Σ v : Fin G.numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    refine Finset.card_le_one.mpr ?_
    rintro ⟨v₁, p₁⟩ h1 ⟨v₂, p₂⟩ h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases hwire_inr v₁ p₁ b h1 with ⟨ha₁, hp₁, hb₁⟩
    rcases hwire_inr v₂ p₂ b h2 with ⟨ha₂, hp₂, hb₂⟩
    have hp_eq := G.ancBit_injective (hb₁.symm.trans hb₂)
    have hsig := hAncPortAt_bij.1 (a₁ := ⟨⟨v₁, ha₁⟩, ⟨p₁.1, hp₁⟩⟩) (a₂ := ⟨⟨v₂, ha₂⟩, ⟨p₂.1, hp₂⟩⟩) hp_eq
    have hv_eq : v₁ = v₂ := congrArg (fun z => z.1.1) hsig
    subst hv_eq
    have hq_eq : (⟨p₁.1, hp₁⟩ : Fin (G.outExtDeg v₁)) = ⟨p₂.1, hp₂⟩ :=
      eq_of_heq (Sigma.ext_iff.mp hsig).2
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hq_eq)))
  let binPortEquiv := G.binPortEquivOf deg portEdge
  refine ⟨G.numVerts, G.numIntEdges, deg, wire, hInt, hIntPos, hExt,
    G.hostOf, G.locIdx, G.isAnchor, G.outExtDeg, inBundleW, hAncDeg,
    G.hostOf_locIdx_inj, fun v p b hb => (hwire_inr v p b hb).1, G.isAnchor_host_unique,
    G.outExtDeg_nonAnc, hBW_symm, hBW_diag, hBW_adj, hDegEq, ?_, ?_, ?_, ?_,
    G.hostOf_card_le, ?_, ?_, G.outExtDeg_anc_le,
    G.binMembers, G.binOf, binPortEquiv, G.binMembers_anc_nil, G.binMembers_nonAnc_len,
    G.binOf_mem, G.binOf_colKey, ?_⟩
  · intro v p
    constructor
    · intro hp
      have ha : G.isAnchor v = true := by
        by_contra hna
        have h0 := G.outExtDeg_nonAnc v (Bool.eq_false_iff.mpr hna); omega
      refine ⟨G.ancBit (ancPortAt v ha ⟨p.1, hp⟩), ?_⟩
      dsimp only [wire]; rw [dif_pos ha, dif_pos hp]
    · rintro ⟨b, hb⟩; exact (hwire_inr v p b hb).2.1
  · intro v u j hj
    rcases hBundle₀ v u j hj with ⟨e, pv, pu, hpv, hpu, hwv, hwu⟩
    exact ⟨e, pv, pu, hpv, hpu, (hwire_inl v pv e).mpr hwv, (hwire_inl u pu e).mpr hwu⟩
  · intro v₁ p₁ v₂ p₂ e h1 h2
    exact hEdgeAdj₀ v₁ p₁ v₂ p₂ e ((hwire_inl v₁ p₁ e).mp h1) ((hwire_inl v₂ p₂ e).mp h2)
  · calc (Finset.univ.image G.hostOf).card
        ≤ (Finset.univ : Finset (Fin G.numHost)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.numHost := Finset.card_fin _
      _ ≤ G.C.W / (G.C.D * G.C.T) := G.numHost_le
  · exact G.host_deg_sum_le deg hDegBin hDegAnc
  · rw [Fintype.sum_equiv G.eV.symm _ (fun x => (deg (G.eV x)) ^ 2)
        (fun v => by rw [G.eV.apply_symm_apply])]
    rw [Fintype.sum_sum_type]
    have h1 : (∑ b : G.BinVert, (deg (G.eV (Sum.inl b))) ^ 2) =
        ∑ b : G.BinVert,
          (binWeight (fun o : G.C.InOcc => G.C.fullDeg o.1 o.2.1 o.2.2) ((G.colBins b.1)[b.2])) ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [hDegBin (G.eV (Sum.inl b)) b (G.eV.symm_apply_apply _)]
    have h2 : (∑ a : G.AncVert, (deg (G.eV (Sum.inr a))) ^ 2) =
        ∑ a : G.AncVert, (2 * (G.ancPortSet a.1).card) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by
        rw [hDegAnc (G.eV (Sum.inr a)) a (G.eV.symm_apply_apply _)]
        have hout : G.outExtDeg (G.eV (Sum.inr a)) = (G.ancPortSet a.1).card := by
          dsimp only [outExtDeg]; rw [G.eV.symm_apply_apply]
        rw [hout]
    rw [h1, h2]
    exact G.sq_deg_raw_le
  · intro table _Nout x
    have hBinWireGen : ∀ (v : Fin G.numVerts) (hv : G.isAnchor v = false)
        (p : G.BinPortType (G.binVertEquiv.symm ⟨v, hv⟩)),
        wire v ((binPortEquiv v hv).symm (G.listPortEquiv (G.binMembers_symm_eq v hv).symm p)) =
          Sum.inl (G.eE (G.binPortToEdge (G.binVertEquiv.symm ⟨v, hv⟩) p).1) := by
      intro v hv p
      rw [hwire_nonAnc v hv]
      let b := G.binVertEquiv.symm ⟨v, hv⟩
      have hb : G.eV.symm v = Sum.inl b := G.binVertEquiv_symm_eq v hv
      have hpe : (binPortEquiv v hv).symm (G.listPortEquiv (G.binMembers_symm_eq v hv).symm p) =
          (portEdge v).symm (Sum.inr ⟨G.eE (G.binPortToEdge b p).1,
            (G.binPortToEdge b p).2.imp
              (fun h => by dsimp only [ep1]; rw [G.eE.symm_apply_apply, h, ← hb, G.eV.apply_symm_apply])
              (fun h => by dsimp only [ep2]; rw [G.eE.symm_apply_apply, h, ← hb, G.eV.apply_symm_apply])⟩) := by
        dsimp only [binPortEquiv, binPortEquivOf]
        simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        congr 1
      rw [hpe]; exact hWireInt₀ v _ _
    refine G.eval_bundled_network K G.numVerts G.numIntEdges G.eE deg wire hInt hExt
      G.isAnchor G.outExtDeg hAncDeg ancPortAt hAncPortAt_bij
      (fun v ha q => by dsimp only [wire]; rw [dif_pos ha, dif_pos q.2])
      (fun v ha q => by
        dsimp only [wire]; rw [dif_pos ha, dif_neg (by omega)]
        exact hAncIntWire₀ v ha q)
      G.binMembers G.binOf G.binOf_mem binPortEquiv table x ?_
    intro assign v hv
    exact G.bin_factor_step K table x assign (G.binVertEquiv.symm ⟨v, hv⟩)
      (G.binMembers v) (G.binMembers_symm_eq v hv)
      (fun p => wire v ((binPortEquiv v hv).symm p)) (hBinWireGen v hv)

end GoodAlphaData

end SimpleOmega94.CompressionColonyPack

open SimpleOmega94

/-! ## Top-Level `theorem solution` Matching `Thm_SimpleOmega94_compression_colony_pack.lean` -/

theorem solution :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let relayIdTab (K : Type) [Field K] (w : ℕ) : (Fin (2 * w) → Bool) → K := fun y =>
      if ∀ j : Fin w,
          y ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left w Nat.zero_lt_two)⟩ =
          y ⟨w + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 w) (Nat.two_mul w).symm⟩
      then 1 else 0
    -- Explicit `alphaPerm` and dyadic colony marking matching `halving_mixing` & `halving_colonies_and_bases`
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      match (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
      | some c => 2 ^ d + c
      | none => 0
    let alphaPerm (ϱ : ℕ) (α : Fin (2 ^ ϱ - 1)) (i : Fin (2 ^ ϱ)) : Fin (2 ^ ϱ) :=
      ⟨polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 % 2 ^ ϱ, Nat.mod_lt _ (Nat.two_pow_pos ϱ)⟩
    let colIntervalLoad (H μ_hi ϱ : ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm i).1 >>> (ϱ - j) = p),
        load v g i
    let colMarkTable (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) : ℕ → ℕ → Fin H → Fin (2 ^ μ_hi) → ℕ → Bool :=
      Nat.rec
        (fun _ v g p => decide (colIntervalLoad H μ_hi ϱ αPerm load v g ϱ p > thresh))
        (fun rem prev r' v g p =>
          if r' ≤ rem then prev r' v g p
          else
            let j := ϱ - (rem + 1)
            decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
            prev rem v g (2 * p) || prev rem v g (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let g' : Fin (2 ^ μ_hi) :=
                  ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) g' p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) g' p')
              else false)
    let colMark (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : Bool :=
      colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh ϱ (ϱ - j) v g p
    let colDepth (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j
          ((αPerm i).1 >>> (ϱ - j))).getD ϱ
    ∀ (K : Type) [Field K] (g_0 D : ℕ),
      1 ≤ g_0 → 1 ≤ D →
      let g_1 : ℕ := g_0 + 1
      let g_col : ℕ := g_1 * 2 ^ (64 * Nat.clog 2 (2 * g_1)) + g_1
      ∀ (H E_host E μ ϱ nExt L T u_min : ℕ)
        (_hϱ1 : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) (_hL : 1 ≤ L) (_hT : 1 ≤ T)
        (_hu1 : 1 ≤ u_min) (_huT : u_min ≤ T)
        (srcH dstH : Fin E_host → Fin H)
        (shiftH : Fin E_host → (Fin μ → Bool))
        (_hNoLoopH : ∀ eh, srcH eh ≠ dstH eh)
        (_hDegH : ∀ h : Fin H,
          (Finset.univ.filter fun eh => srcH eh = h).card +
          (Finset.univ.filter fun eh => dstH eh = h).card ≤ g_0)
        (numSlots : Fin H → ℕ)
        (_hSlotsPos : ∀ h, 1 ≤ numSlots h)
        (extDeg : ∀ h : Fin H, Fin (numSlots h) → (Fin μ → Bool) → ℕ)
        (extWire : ∀ h s x, Fin (extDeg h s x) → Fin nExt)
        (_hExtInj : ∀ h₁ s₁ x₁ p₁ h₂ s₂ x₂ p₂,
          extWire h₁ s₁ x₁ p₁ = extWire h₂ s₂ x₂ p₂ →
          (⟨h₁, s₁, x₁, p₁⟩ :
            Σ (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool), Fin (extDeg h s x)) =
          ⟨h₂, s₂, x₂, p₂⟩)
        (_hExtSingle : ∀ h s x, 0 < extDeg h s x → numSlots h = 1)
        (src dst : Fin E → Σ h : Fin H, Fin (numSlots h))
        (shift : Fin E → (Fin μ → Bool))
        (width : Fin E → (Fin μ → Bool) → ℕ),
        let intDeg (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e)))
        let fullDeg (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
          extDeg h s x + intDeg h s x
        (∀ e, ∃ eh : Fin E_host,
          (((src e).1 = srcH eh ∧ (dst e).1 = dstH eh) ∨
           ((src e).1 = dstH eh ∧ (dst e).1 = srcH eh)) ∧
          shift e = shiftH eh) →
        (∀ h s x, intDeg h s x = 0 ∨ u_min ≤ intDeg h s x) →
        (∀ h x, (∑ s : Fin (numSlots h), fullDeg h s x) ≤ D * T) →
        (∀ h s x, 2 * extDeg h s x ≤ T) →
        (∑ h : Fin H, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool,
          if 0 < intDeg h s x then fullDeg h s x else 0) ≤ L →
        (∑ h : Fin H, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool,
          if 0 < intDeg h s x then (fullDeg h s x) ^ 2 else 0) ≤ L * T →
        48 * D * nExt ≤ L →
        4 * H * 2 ^ (μ - ϱ) * D * T ≤ L →
        let hiBits (x : Fin μ → Bool) : Fin (2 ^ (μ - ϱ)) :=
          ⟨bitsToNat (fun k : Fin (μ - ϱ) => x ⟨ϱ + k.1, by omega⟩), bitsToNat_lt _⟩
        let loBits (x : Fin μ → Bool) : Fin (2 ^ ϱ) :=
          ⟨bitsToNat (fun k : Fin ϱ => x ⟨k.1, by omega⟩), bitsToNat_lt _⟩
        let combineBits (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Fin μ → Bool :=
          fun k => if _hk : k.1 < ϱ then Nat.testBit i.1 k.1 else Nat.testBit g.1 (k.1 - ϱ)
        let srcExt (e : Fin (E_host + H)) : Fin (2 * H) :=
          if he : e.1 < E_host then ⟨(srcH ⟨e.1, he⟩).1, by omega⟩
          else ⟨e.1 - E_host, by omega⟩
        let dstExt (e : Fin (E_host + H)) : Fin (2 * H) :=
          if he : e.1 < E_host then ⟨(dstH ⟨e.1, he⟩).1, by omega⟩
          else ⟨H + (e.1 - E_host), by omega⟩
        let shiftExtHi (e : Fin (E_host + H)) : Fin (2 ^ (μ - ϱ)) :=
          if he : e.1 < E_host then hiBits (shiftH ⟨e.1, he⟩) else ⟨0, Nat.two_pow_pos _⟩
        let shiftExtLo (e : Fin (E_host + H)) : Fin (2 ^ ϱ) :=
          if he : e.1 < E_host then loBits (shiftH ⟨e.1, he⟩) else ⟨0, Nat.two_pow_pos _⟩
        let stepExt (_ : Fin (E_host + H)) : ℕ := 64 * Nat.clog 2 (2 * g_1)
        let loadExt (v : Fin (2 * H)) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℝ :=
          let bx := combineBits g i
          if hv : v.1 < H then
            ((∑ s : Fin (numSlots ⟨v.1, hv⟩),
              if 0 < intDeg ⟨v.1, hv⟩ s bx then fullDeg ⟨v.1, hv⟩ s bx else 0 : ℕ) : ℝ)
          else
            ((D * ∑ s : Fin (numSlots ⟨v.1 - H, by omega⟩),
              if 0 < intDeg ⟨v.1 - H, by omega⟩ s bx then
                2 * extDeg ⟨v.1 - H, by omega⟩ s bx
              else 0 : ℕ) : ℝ)
        let totalMarked (α : Fin (2 ^ ϱ - 1)) : ℕ :=
          ∑ v : Fin (2 * H), ∑ g : Fin (2 ^ (μ - ϱ)), ∑ j : Fin (ϱ + 1),
            ∑ p : Fin (2 ^ j.1),
              cond (colMark (2 * H) (E_host + H) (μ - ϱ) ϱ srcExt dstExt shiftExtHi shiftExtLo
                stepExt (alphaPerm ϱ α) loadExt (24 * ((D * T : ℕ) : ℝ)) v g j.1 p.1) 1 0
        let W : ℕ := 36 * L
        let M_bin : ℕ := T / u_min + 1
        let InOcc := Σ (h : Fin H), Fin (numSlots h) × (Fin μ → Bool)
        -- (2a) Existence of a good `α`
        (∃ α : Fin (2 ^ ϱ - 1), totalMarked α ≤ L / (D * T)) ∧
        -- (2b) Deterministic colony host graph + bin packing + canonical bundling for EVERY good `α`
        ∀ (α : Fin (2 ^ ϱ - 1)), totalMarked α ≤ L / (D * T) →
          let colDep (v : Fin (2 * H)) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
            colDepth (2 * H) (E_host + H) (μ - ϱ) ϱ srcExt dstExt shiftExtHi shiftExtLo
              stepExt (alphaPerm ϱ α) loadExt (24 * ((D * T : ℕ) : ℝ)) v g i
          let colPref (v : Fin (2 * H)) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
            (alphaPerm ϱ α i).1 >>> (ϱ - colDep v g i)
          ∃ (numHost : ℕ) (adj : Fin numHost → Fin numHost → Bool)
            (hostColKey : Fin numHost ↪ Fin (2 * H) × Fin (2 ^ (μ - ϱ)) × ℕ × ℕ),
            let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
              Nat.rec (fun u v => u = v)
                (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
            numHost ≤ W / (D * T) ∧
            (∀ u v, adj u v = adj v u) ∧
            (∀ u, adj u u = false) ∧
            (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g_col) ∧
            -- Exact bijection between `Fin numHost` and active dyadic colonies `(v, g, j, p)`
            (∀ v g i, (v, g, colDep v g i, colPref v g i) ∈ Set.range hostColKey) ∧
            (∀ u, ∃ v g i, hostColKey u = (v, g, colDep v g i, colPref v g i)) ∧
            (∀ u₁ u₂, adj u₁ u₂ = true ↔
              u₁ ≠ u₂ ∧ ∃ (e : Fin (E_host + H)) (g₁ : Fin (2 ^ (μ - ϱ))) (i₁ : Fin (2 ^ ϱ)),
                let g₂ : Fin (2 ^ (μ - ϱ)) :=
                  ⟨g₁.1 ^^^ (shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (shiftExtHi e).2⟩
                let i₂ : Fin (2 ^ ϱ) :=
                  ⟨i₁.1 ^^^ (shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (shiftExtLo e).2⟩
                (hostColKey u₁ = (srcExt e, g₁, colDep (srcExt e) g₁ i₁, colPref (srcExt e) g₁ i₁) ∧
                 hostColKey u₂ = (dstExt e, g₂, colDep (dstExt e) g₂ i₂, colPref (dstExt e) g₂ i₂)) ∨
                (hostColKey u₁ = (dstExt e, g₁, colDep (dstExt e) g₁ i₁, colPref (dstExt e) g₁ i₁) ∧
                 hostColKey u₂ = (srcExt e, g₂, colDep (srcExt e) g₂ i₂, colPref (srcExt e) g₂ i₂))) ∧
            ∀ (numCols : ℕ) (col : Fin numHost → Fin numCols),
              (∀ u v, u ≠ v → walkReach 2 u v → col u ≠ col v) →
              ∃ (numVerts numIntEdges : ℕ)
                (deg : Fin numVerts → ℕ)
                (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                (hInt : ∀ e : Fin numIntEdges,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (hIntPos : ∀ e : Fin numIntEdges,
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card)
                (hExt : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hostOf : Fin numVerts → Fin numHost)
                (locIdx : Fin numVerts → Fin (100 * D))
                (isAnchor : Fin numVerts → Bool)
                (outExtDeg : Fin numVerts → ℕ)
                (inBundleW : Fin numVerts → Fin numVerts → ℕ)
                (hAncDeg : ∀ v : Fin numVerts, isAnchor v = true → deg v = 2 * outExtDeg v),
                -- All host-graph, bundling, and size hypotheses of `local_arity_concentration`
                (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) ∧
                (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) ∧
                (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) ∧
                (∀ v, isAnchor v = false → outExtDeg v = 0) ∧
                (∀ u v, inBundleW u v = inBundleW v u) ∧
                (∀ u, inBundleW u u = 0) ∧
                (∀ u v, 0 < inBundleW u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                (∀ v, deg v = outExtDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
                (∀ v (p : Fin (deg v)), p.1 < outExtDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                  ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                    pv.1 = outExtDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                        (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                        inBundleW v u') + j ∧
                    pu.1 = outExtDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                        (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                        inBundleW u v') + j ∧
                    wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
                (∀ v₁ p₁ v₂ p₂ e,
                  wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
                  hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
                (Finset.univ.image hostOf).card ≤ W / (D * T) ∧
                (∀ h : Fin numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D) ∧
                (∀ h : Fin numHost,
                  (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * D * T) ∧
                (∑ v : Fin numVerts, (deg v) ^ 2) ≤ W * T ∧
                (∀ v : Fin numVerts, isAnchor v = true → outExtDeg v ≤ 12 * T) ∧
                -- Explicit anchor (`relayIdTab`) and bin (`≤ M_bin` members) structure + exact eval
                ∃ (binMembers : Fin numVerts → List InOcc)
                  (binOf : { o : InOcc // 0 < intDeg o.1 o.2.1 o.2.2 } ≃
                    Σ v : { v : Fin numVerts // isAnchor v = false }, Fin (binMembers v.1).length)
                  (binPortEquiv : ∀ (v : Fin numVerts), isAnchor v = false →
                    Fin (deg v) ≃
                      Σ (i : Fin (binMembers v).length),
                        let o := (binMembers v)[i]
                        Fin (extDeg o.1 o.2.1 o.2.2) ⊕
                        (Σ' (e : Fin E) (_ : src e = ⟨o.1, o.2.1⟩), Fin (width e o.2.2)) ⊕
                        (Σ' (e : Fin E) (_ : dst e = ⟨o.1, o.2.1⟩),
                          Fin (width e (xorVec o.2.2 (shift e))))),
                  (∀ v, isAnchor v = true → binMembers v = []) ∧
                  (∀ v, isAnchor v = false →
                    1 ≤ (binMembers v).length ∧ (binMembers v).length ≤ M_bin) ∧
                  (∀ o : { o : InOcc // 0 < intDeg o.1 o.2.1 o.2.2 },
                    (binMembers (binOf o).1.1)[(binOf o).2] = o.1) ∧
                  (∀ o : { o : InOcc // 0 < intDeg o.1 o.2.1 o.2.2 },
                    let hv : Fin (2 * H) := ⟨o.1.1.1, by omega⟩
                    let g := hiBits o.1.2.2
                    let i := loBits o.1.2.2
                    hostColKey (hostOf (binOf o).1.1) = (hv, g, colDep hv g i, colPref hv g i)) ∧
                  ∀ (table : ∀ (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool),
                      (Fin (extDeg h s x) → Bool) →
                      ((e : Fin E) → src e = ⟨h, s⟩ → Fin (width e x) → Bool) →
                      ((e : Fin E) → dst e = ⟨h, s⟩ → Fin (width e (xorVec x (shift e))) → Bool) → K),
                    let Nout : TensorNet K nExt :=
                      { numVerts := numVerts
                        numIntEdges := numIntEdges
                        deg := deg
                        wire := wire
                        int_deg_le_two := hInt
                        ext_deg_le_one := hExt
                        table := fun v y =>
                          if ha : isAnchor v = true then
                            relayIdTab K (outExtDeg v) (fun q => y (q.cast (hAncDeg v ha).symm))
                          else
                            ∏ i : Fin (binMembers v).length,
                              let o := (binMembers v)[i]
                              let rd := fun p =>
                                y ((binPortEquiv v (Bool.eq_false_iff.mpr ha)).symm ⟨i, p⟩)
                              table o.1 o.2.1 o.2.2
                                (fun p => rd (Sum.inl p))
                                (fun e he b => rd (Sum.inr (Sum.inl ⟨e, he, b⟩)))
                                (fun e he b => rd (Sum.inr (Sum.inr ⟨e, he, b⟩))) }
                    ∀ x : Fin nExt → Bool,
                      Nout.eval x *
                        (∏ h : Fin H, ∏ s : Fin (numSlots h), ∏ bx : Fin μ → Bool,
                          if h0 : intDeg h s bx = 0 then
                            table h s bx (fun p => x (extWire h s bx p))
                              (fun e he b => False.elim (by
                                have hle : width e bx ≤ intDeg h s bx :=
                                  Nat.le_trans
                                    (Finset.single_le_sum (f := fun e' : Fin E => width e' bx)
                                      (fun _ _ => Nat.zero_le _)
                                      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                                    (Nat.le_add_right _ _)
                                have := b.2; omega))
                              (fun e he b => False.elim (by
                                have hle : width e (xorVec bx (shift e)) ≤ intDeg h s bx :=
                                  Nat.le_trans
                                    (Finset.single_le_sum
                                      (f := fun e' : Fin E => width e' (xorVec bx (shift e')))
                                      (fun _ _ => Nat.zero_le _)
                                      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                                    (Nat.le_add_left _ _)
                                have := b.2; omega))
                          else 1) =
                      ∑ assign : (e : Fin E) → (bx : Fin μ → Bool) → Fin (width e bx) → Bool,
                        ∏ h : Fin H, ∏ s : Fin (numSlots h), ∏ bx : Fin μ → Bool,
                          table h s bx (fun p => x (extWire h s bx p))
                            (fun e _ b => assign e bx b)
                            (fun e _ b => assign e (xorVec bx (shift e)) b) := by
  intro xorVec relayIdTab polyMulLoop polyMulBits polyRemLoop polyRemBits polyMulModBits
    isIrredPolyBits irredPoly alphaPerm colIntervalLoad colMarkTable colMark colDepth
    K _ g_0 D hg0 hD g_1 g_col H E_host E μ ϱ nExt L T u_min hϱ1 hϱμ hL hT hu1 huT
    srcH dstH shiftH hNoLoopH hDegH numSlots hSlotsPos extDeg extWire hExtInj hExtSingle
    src dst shift width intDeg fullDeg hEdgeHost hMinInt hRowLoad hExtBound hTotLoad hSqLoad
    hExtSize hHostSize
  let C : SimpleOmega94.CompressionColonyPack.ColonyPackData :=
    { g_0 := g_0, D := D, hg0 := hg0, hD := hD, H := H, E_host := E_host, E := E,
      μ := μ, ϱ := ϱ, nExt := nExt, L := L, T := T, u_min := u_min,
      hϱ1 := hϱ1, hϱμ := hϱμ, hL := hL, hT := hT, hu1 := hu1, huT := huT,
      srcH := srcH, dstH := dstH, shiftH := shiftH, hNoLoopH := hNoLoopH, hDegH := hDegH,
      numSlots := numSlots, hSlotsPos := hSlotsPos, extDeg := extDeg, extWire := extWire,
      hExtInj := hExtInj, hExtSingle := hExtSingle, src := src, dst := dst, shift := shift,
      width := width, hEdgeHost := hEdgeHost, hMinInt := hMinInt, hRowLoad := hRowLoad,
      hExtBound := hExtBound, hTotLoad := hTotLoad, hSqLoad := hSqLoad,
      hExtSize := hExtSize, hHostSize := hHostSize }
  refine ⟨C.exists_good_alpha, fun α hGood => ?_⟩
  let G : SimpleOmega94.CompressionColonyPack.GoodAlphaData := ⟨C, α, hGood⟩
  exact ⟨G.numHost, G.adj, G.hostColKey, G.numHost_le, G.adj_symm, G.adj_irrefl, G.adj_deg_le,
    G.mem_range_hostColKey, G.hostColKey_spec, G.adj_iff,
    fun numCols col hCol => G.build_bundled_network K numCols col hCol⟩
