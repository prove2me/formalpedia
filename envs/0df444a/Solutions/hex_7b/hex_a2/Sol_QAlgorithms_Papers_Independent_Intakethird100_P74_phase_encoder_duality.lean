-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P74.phase_encoder_duality
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:04:12.638461+00:00
-- url     : https://prove2.me/submissions/7d043018-0cfa-4fea-a988-703400a8259a

import Definitions.hex_a5.hex_63.Def_QAlgorithms_Papers_Independent_Intakethird100_P74

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P74
open scoped ComplexConjugate Matrix

namespace P74Aux

def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

lemma toZ_inj : Function.Injective toZ := by
  intro a b h; cases a <;> cases b <;> simp_all [toZ]

lemma toZ_decide_mod (s : ℕ) : toZ (decide (s % 2 = 1)) = (s : ZMod 2) := by
  rw [← ZMod.natCast_mod s 2]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h, toZ]

lemma toZ_toNat (b : Bool) : ((b.toNat : ℕ) : ZMod 2) = toZ b := by
  cases b <;> simp [toZ]

lemma toZ_decide_forall {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    toZ (decide (∀ k, P k)) = ∏ k, toZ (decide (P k)) := by
  by_cases h : ∀ k, P k
  · simp [h, toZ]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, toZ])]
    have : ¬ ∀ k, P k := fun h' => hk (h' k)
    simp [this, toZ]

def bitsOf (n : ℕ) (i : Fin (2 ^ n)) : Fin n → Bool := fun k => Nat.testBit i.val k.val

lemma bitsOf_inj (n : ℕ) : Function.Injective (bitsOf n) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact congrFun h ⟨k, hk⟩
  · push Not at hk
    have hi : i.val < 2 ^ k := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)
    have hj : j.val < 2 ^ k := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) hk)
    rw [Nat.testBit_eq_false_of_lt hi, Nat.testBit_eq_false_of_lt hj]

lemma bitsOf_bij (n : ℕ) : Function.Bijective (bitsOf n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨bitsOf_inj n, by simp⟩

def Fm (a b : Bool) : ZMod 2 := toZ (!b || a)

def Gm (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  fun i j => toZ (polarEntry n i j)

lemma Gm_eq (n : ℕ) (i j : Fin (2 ^ n)) :
    Gm n i j = ∏ k : Fin n, Fm (bitsOf n i (Fin.rev k)) (bitsOf n j k) := by
  unfold Gm polarEntry
  rw [toZ_decide_forall]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fm, bitsOf, Fin.val_rev]
  have : n - (k.val + 1) = n - 1 - k.val := by omega
  rw [this]
  congr 1
  by_cases ha : Nat.testBit j.val k.val = true <;> by_cases hb : Nat.testBit i.val (n - 1 - k.val) = true <;> simp_all

lemma Fm_sum (a c : Bool) : ∑ b : Bool, Fm a b * Fm b c = if a = c then 1 else 0 := by
  cases a <;> cases c <;> decide

lemma Gm_mul_self (n : ℕ) : Gm n * Gm n = 1 := by
  ext k i
  rw [Matrix.mul_apply]
  simp_rw [Gm_eq]
  rw [show (∑ j, (∏ m : Fin n, Fm (bitsOf n k (Fin.rev m)) (bitsOf n j m)) *
      ∏ m : Fin n, Fm (bitsOf n j (Fin.rev m)) (bitsOf n i m)) =
      ∑ b : Fin n → Bool, (∏ m : Fin n, Fm (bitsOf n k (Fin.rev m)) (b m)) *
      ∏ m : Fin n, Fm (b (Fin.rev m)) (bitsOf n i m) from
      (bitsOf_bij n).sum_comp (fun b => (∏ m : Fin n, Fm (bitsOf n k (Fin.rev m)) (b m)) *
        ∏ m : Fin n, Fm (b (Fin.rev m)) (bitsOf n i m))]
  have hre : ∀ b : Fin n → Bool, (∏ m : Fin n, Fm (b (Fin.rev m)) (bitsOf n i m)) =
      ∏ m : Fin n, Fm (b m) (bitsOf n i (Fin.rev m)) := by
    intro b
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun m => by simp)
  simp_rw [hre, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m c => Fm (bitsOf n k (Fin.rev m)) c * Fm c (bitsOf n i (Fin.rev m)))]
  simp_rw [Fm_sum]
  rw [Matrix.one_apply]
  by_cases h : k = i
  · subst h; simp
  · rw [if_neg h]
    have : bitsOf n k ≠ bitsOf n i := fun h' => h (bitsOf_inj n h')
    obtain ⟨m, hm⟩ := Function.ne_iff.mp this
    apply Finset.prod_eq_zero (Finset.mem_univ (Fin.rev m))
    simp [hm]


def vZ {N : ℕ} (z : Qubits N) : Fin N → ZMod 2 := fun j => toZ (z j)

lemma vZ_inj {N : ℕ} : Function.Injective (vZ (N := N)) := by
  intro a b h; funext j; exact toZ_inj (congrFun h j)

lemma vZ_enc (n : ℕ) (z : Qubits (2 ^ n)) : vZ (polarEncode n false z) = vZ z ᵥ* Gm n := by
  funext j
  simp only [vZ, polarEncode, Matrix.vecMul, dotProduct, Gm]
  rw [toZ_decide_mod]; push_cast
  simp [toZ_toNat]

lemma vZ_encT (n : ℕ) (z : Qubits (2 ^ n)) : vZ (polarEncode n true z) = Gm n *ᵥ vZ z := by
  funext j
  simp only [vZ, polarEncode, Matrix.mulVec, dotProduct, Gm]
  rw [toZ_decide_mod]; push_cast
  simp [toZ_toNat, mul_comm]

lemma enc_enc (n : ℕ) (z : Qubits (2 ^ n)) : polarEncode n false (polarEncode n false z) = z := by
  apply vZ_inj
  rw [vZ_enc, vZ_enc, Matrix.vecMul_vecMul, Gm_mul_self, Matrix.vecMul_one]

lemma toZ_dot {n : ℕ} (a b : Qubits (2 ^ n)) : toZ (dotParity a b) = vZ a ⬝ᵥ vZ b := by
  simp only [dotParity, dotProduct, vZ]
  rw [toZ_decide_mod]; push_cast
  simp [toZ_toNat]

lemma dot_enc (n : ℕ) (x y : Qubits (2 ^ n)) :
    dotParity (polarEncode n true x) (polarEncode n false y) = dotParity x y := by
  apply toZ_inj
  rw [toZ_dot, toZ_dot, vZ_enc, vZ_encT, dotProduct_comm, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Gm_mul_self, Matrix.one_mulVec, dotProduct_comm]

lemma bitSign_prod {n : ℕ} (a c : Qubits (2 ^ n)) :
    ∏ i, bitSign (a i && c i) = bitSign (dotParity a c) := by
  have h1 : ∀ b : Bool, bitSign b = (-1 : ℂ) ^ b.toNat := by intro b; cases b <;> simp [bitSign]
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]
  rw [neg_one_pow_eq_pow_mod_two]
  simp only [dotParity]
  have h2 : ∀ i, (a i && c i).toNat = (a i).toNat * (c i).toNat := by
    intro i; cases a i <;> cases c i <;> simp
  simp_rw [h2]
  rcases Nat.mod_two_eq_zero_or_one (∑ i, (a i).toNat * (c i).toNat) with h | h <;> simp [h]


variable {B E S1 S2 : Type}
variable [Fintype B] [Fintype E] [Fintype S1] [Fintype S2]
variable [DecidableEq B] [DecidableEq E] [DecidableEq S1] [DecidableEq S2]

def tau (n : ℕ) (y : Fin (2 ^ n) → Bool × B × S1 × S2) : Fin (2 ^ n) → Bool × B × S1 × S2 :=
  fun i => (polarEncode n false (fun j => (y j).1) i, (y i).2)

lemma U_apply (d : WiretapData B E S1 S2) (n : ℕ) (y z : Fin (2 ^ n) → Bool × B × S1 × S2) :
    referenceEncoder d n y z = if z = tau n y then 1 else 0 := by
  unfold referenceEncoder
  rw [Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (fun i => (z i).1) = polarEncode n false (fun i => (y i).1) := by
      rw [h2, enc_enc]
    funext i
    exact Prod.ext (congrFun h3 i) (h1 i).symm
  · rintro rfl
    refine ⟨fun i => rfl, ?_⟩
    simp only [tau]
    rw [enc_enc]

lemma conj_apply (d : WiretapData B E S1 S2) (n : ℕ)
    (P : Matrix (Fin (2 ^ n) → Bool × B × S1 × S2) (Fin (2 ^ n) → Bool × B × S1 × S2) ℂ)
    (y y' : Fin (2 ^ n) → Bool × B × S1 × S2) :
    (referenceEncoder d n * P * (referenceEncoder d n)ᴴ) y y' = P (tau n y) (tau n y') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_apply]
  simp [Finset.sum_ite_eq']


lemma sqrt_pow_two (N : ℕ) : Real.sqrt ((2 : ℝ) ^ N) = Real.sqrt 2 ^ N := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by norm_num)]

lemma part1 (d : WiretapData B E S1 S2) (n : ℕ) (x : Qubits (2 ^ n)) :
    encodedPhaseOutput d n x =
      referenceEncoder d n * QAlgorithms.Papers.Independent.Information100.P56.productOutput (2 ^ n) (phaseBob d) (polarEncode n true x) *
        (referenceEncoder d n)ᴴ := by
  ext y y'
  rw [conj_apply]
  simp only [encodedPhaseOutput, QAlgorithms.Papers.Independent.Information100.P56.productOutput,
    phaseBob, traceRight, pureDensity, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun e => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  have key : ∀ y : Fin (2 ^ n) → Bool × B × S1 × S2,
      encodedPhaseVector d n x (y, e) = ∏ i, phaseVector d (polarEncode n true x i) (tau n y i, e i) := by
    intro y
    simp only [encodedPhaseVector, phaseVector, tau]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, bitSign_prod (polarEncode n true x), dot_enc]
    simp [sqrt_pow_two]
  rw [key, key]

lemma part2 (d : WiretapData B E S1 S2) (n : ℕ) (i : Fin (2 ^ n)) (b : Bool) :
    actualPhaseSplit d n i b =
      idTensorSuperop (conjSuperop (referenceEncoder d n))
        (splitOutput n true (phaseBob d) i b) := by
  ext p q
  simp only [actualPhaseSplit, idTensorSuperop, conjSuperop, splitOutput, Matrix.of_apply]
  by_cases h : p.1 = q.1
  · simp only [h, if_true]
    have hm : (Matrix.of fun i_1 i' => (((2 : ℝ) ^ (2 ^ n - 1))⁻¹ : ℂ) *
        ∑ u ∈ Finset.univ.filter (fun u : Qubits (2 ^ n) => u i = b ∧
          ∀ j : polarSideIndices n true i, u j.val = q.1 j),
          QAlgorithms.Papers.Independent.Information100.P56.productOutput (2 ^ n) (phaseBob d)
            (polarEncode n true u) i_1 i') =
        (((2 : ℝ) ^ (2 ^ n - 1))⁻¹ : ℂ) • ∑ u ∈ Finset.univ.filter (fun u : Qubits (2 ^ n) => u i = b ∧
          ∀ j : polarSideIndices n true i, u j.val = q.1 j),
          QAlgorithms.Papers.Independent.Information100.P56.productOutput (2 ^ n) (phaseBob d)
            (polarEncode n true u) := by
      ext a c; simp [Matrix.sum_apply]
    rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, part1]
  · simp only [h, if_false]
    have : (Matrix.of fun (_ : Fin (2 ^ n) → Bool × B × S1 × S2) (_ : Fin (2 ^ n) → Bool × B × S1 × S2) => (0 : ℂ)) = 0 := rfl
    rw [this]; simp

end P74Aux

open QAlgorithms.Papers.Independent.Intakethird100.P74

theorem solution {B E S1 S2 : Type} [Fintype B] [Fintype E] [Fintype S1] [Fintype S2]
    [DecidableEq B] [DecidableEq E] [DecidableEq S1] [DecidableEq S2]
    (d : WiretapData B E S1 S2) (hd : d.Valid) :
    (∀ (n : ℕ) (x : Qubits (2 ^ n)), encodedPhaseOutput d n x =
      referenceEncoder d n * QAlgorithms.Papers.Independent.Information100.P56.productOutput (2 ^ n) (phaseBob d) (polarEncode n true x) *
        (referenceEncoder d n)ᴴ) ∧
    (∀ (n : ℕ) (i : Fin (2 ^ n)) (b : Bool), actualPhaseSplit d n i b =
      idTensorSuperop (conjSuperop (referenceEncoder d n))
        (splitOutput n true (phaseBob d) i b)) :=
  ⟨fun n x => P74Aux.part1 d n x, fun n i b => P74Aux.part2 d n i b⟩
