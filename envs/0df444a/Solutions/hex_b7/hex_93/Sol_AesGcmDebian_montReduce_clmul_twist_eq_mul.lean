-- Prove2me | solution 1 for AesGcmDebian.montReduce_clmul_twist_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T20:42:58.956603+00:00
-- url     : https://prove2.me/submissions/505827d3-d58b-473a-aaba-e1dbf59ab246

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
/-! # The GHASH bridge: OpenSSL's Karatsuba + reflected reduction equals SP 800-38D `•`

Polynomials over GF(2): `poly v` reads the bits of `v` lsb-first (`X^i` for bit `i`), the field
element `phi v` reads them msb-first (SP 800-38D's `x_0 … x_127`). `phi v = reflect 127 (poly v)`.

* `gmul_inv` / `ι_mul`: Algorithm 1 computes `phi (X • Y) ≡ phi X * phi Y (mod P)`,
  `P = X^128 + X^7 + X^2 + X + 1` (`ι` = the quotient map to `AdjoinRoot P`).
* `twist_phi`: `X * phi (twist H) ≡ phi H (mod P)` (the twisted key is `H / α`).
* `core_identity`: the code (`core`: three PMULLs, Karatsuba recombination, two folding PMULLs by
  `0xc2 << 56`) satisfies `X^128 * poly W = poly x * poly t + Q * reflect 128 P` exactly
  (Montgomery reduction by `X^128` modulo the reflected polynomial).
* `bridge`: reflecting that identity at degree 255 gives `phi W ≡ phi x * phi H`, so
  `W = x • H` (`core_eq_mul`).
-/

namespace AesGcmDebian.M8

open Polynomial AesGcmDebian


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem natDegree_poly {n : ℕ} (v : BitVec n) : (poly v).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_poly, BitVec.getLsbD_of_ge v j (by omega)]; rfl

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

def Rc : BitVec 128 := 0xe1#128 <<< 120

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1

/-! ## twist -/

theorem phi_shl (v : BitVec 128) :
    X * phi (v <<< 1) + (if v.getMsbD 0 then 1 else 0) = phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getMsbD 0 = true then (1 : (ZMod 2)[X]) else 0).coeff 0 =
        if v.getMsbD 0 then 1 else 0 := by split <;> simp
    rw [coeff_add, e0, coeff_X_mul_zero, coeff_phi]; simp
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    have e : (if v.getMsbD 0 = true then (1 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
      split <;> simp [coeff_one]
    rw [e, add_zero]
    simp only [BitVec.getMsbD_shiftLeft]

def C1 : BitVec 128 := 0xc2000000000000000000000000000001#128

theorem C1_bits : ∀ j < 128, C1.getMsbD j = (j == 0 || j == 1 || j == 6 || j == 127) := by decide

theorem phi_C1 : phi C1 = 1 + X + X ^ 6 + X ^ 127 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [C1_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 6
    · subst h2; decide
    by_cases h7 : j = 127
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : C1.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 6 ∧ j ≠ 127 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

theorem twist_phi (H : BitVec 128) :
    X * phi (AesGcmDebian.twist H) = phi H + if H.msb then Pgcm else 0 := by
  have h := phi_shl H
  have hm : H.msb = H.getMsbD 0 := rfl
  unfold AesGcmDebian.twist
  rw [hm]
  cases hv : H.getMsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, show (0xc2000000000000000000000000000001#128 : BitVec 128) = C1 from rfl, phi_C1, Pgcm_eq]
    generalize phi (H <<< 1) = a at h ⊢
    generalize phi H = b at h ⊢
    linear_combination h + (-1 : (ZMod 2)[X]) * two_eq_zero'

/-! ## reflection -/

theorem phi_eq_reflect (v : BitVec 128) : phi v = reflect 127 (poly v) := by
  ext j
  rw [coeff_reflect, coeff_phi]
  by_cases h : j ≤ 127
  · rw [revAt_le h, coeff_poly]
    have h2 : j < 128 := by omega
    simp [BitVec.getMsbD_eq_getLsbD, h2]
  · rw [← revAtFun_eq, revAtFun, if_neg h, coeff_poly]
    have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    rw [this, BitVec.getLsbD_of_ge v j (by omega)]

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

set_option maxRecDepth 20000 in
theorem eq_of_ι_phi {a b : BitVec 128} (h : ι (phi a) = ι (phi b)) : a = b := by
  apply phi_inj
  rw [AdjoinRoot.mk_eq_mk] at h
  have h128 : Pgcm.natDegree = 128 := natDegree_Pgcm
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree := natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < Pgcm.natDegree := by omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0

theorem natDegree_Pstar :
    ((X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1 : (ZMod 2)[X])).natDegree ≤ 128 := by
  compute_degree

theorem reflect_Pstar : reflect 128 (X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1 : (ZMod 2)[X]) = Pgcm := by
  rw [Pgcm_eq]
  simp only [reflect_add, reflect_monomial, reflect_one]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  norm_num
  ring

theorem reflect_128 (p : (ZMod 2)[X]) (hp : p.natDegree ≤ 127) : reflect 128 p = reflect 127 p * X := by
  have := reflect_mul (F := 127) (G := 1) p 1 hp (by simp)
  simpa [reflect_one] using this

/-- The bridge: a 128-bit `W` whose polynomial satisfies OpenSSL's reflected Montgomery identity
    is the SP 800-38D product. -/
theorem bridge (W A H : BitVec 128) (Q : (ZMod 2)[X]) (hQ : Q.natDegree ≤ 127)
    (hcode : X ^ 128 * poly W = poly A * poly (AesGcmDebian.twist H) +
      Q * (X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1)) :
    W = Sp80038D.mul A H := by
  have r := congrArg (reflect (128 + 127)) hcode
  rw [reflect_add, reflect_mul (F := 128) (G := 127) _ _ (natDegree_X_pow_le 128) (natDegree_poly W),
    show 128 + 127 = 127 + 128 from rfl,
    reflect_mul (F := 127) (G := 128) _ _ (natDegree_poly A) ((natDegree_poly _).trans (by norm_num)),
    reflect_mul (F := 127) (G := 128) _ _ hQ natDegree_Pstar, reflect_monomial, revAt_le (le_refl _),
    Nat.sub_self, pow_zero, one_mul, reflect_Pstar, reflect_128 _ ((natDegree_poly _).trans (by norm_num)),
    ← phi_eq_reflect, ← phi_eq_reflect, ← phi_eq_reflect] at r
  apply eq_of_ι_phi
  have t := congrArg ι (twist_phi H)
  rw [ι_mul, r, map_add, map_mul, map_mul, map_mul, ι_P, mul_zero, add_zero]
  have e : ι (if H.msb = true then Pgcm else 0) = 0 := by split <;> simp [ι_P]
  rw [map_add, e, add_zero] at t
  rw [← t, map_mul]; ring

/-! ## The code side -/

def c64 : BitVec 64 := 0xc200000000000000#64

theorem poly_append {m n : ℕ} (a : BitVec m) (b : BitVec n) :
    poly (a ++ b) = poly b + X ^ n * poly a := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly, BitVec.getLsbD_append]
  by_cases h : j < n
  · have : ¬ n ≤ j := by omega
    simp [h, this]
  · have h' : n ≤ j := by omega
    simp [h, h', BitVec.getLsbD_of_ge b j h']

theorem poly_split128 (v : BitVec 128) :
    poly v = poly (v.extractLsb' 0 64) + X ^ 64 * poly (v.extractLsb' 64 64) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_split256 (P : BitVec 256) :
    poly P = poly (P.extractLsb' 0 64) + X ^ 64 * poly (P.extractLsb' 64 64) +
      X ^ 128 * poly (P.extractLsb' 128 64) + X ^ 192 * poly (P.extractLsb' 192 64) := by
  ext j
  simp only [coeff_add, coeff_X_pow_mul', coeff_poly, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have e1 : ¬ 64 ≤ j := by omega
    have e2 : ¬ 128 ≤ j := by omega
    have e3 : ¬ 192 ≤ j := by omega
    simp [h1, e1, e2, e3]
  by_cases h2 : j < 128
  · have e1 : 64 ≤ j := by omega
    have e2 : ¬ 128 ≤ j := by omega
    have e3 : ¬ 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show j - 64 < 64 by omega, show 64 + (j - 64) = j by omega]
  by_cases h3 : j < 192
  · have e1 : 64 ≤ j := by omega
    have e2 : 128 ≤ j := by omega
    have e3 : ¬ 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show ¬ j - 64 < 64 by omega, show j - 128 < 64 by omega,
      show 128 + (j - 128) = j by omega]
  by_cases h4 : j < 256
  · have e1 : 64 ≤ j := by omega
    have e2 : 128 ≤ j := by omega
    have e3 : 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show ¬ j - 64 < 64 by omega, show ¬ j - 128 < 64 by omega,
      show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega]
  · have e1 : 64 ≤ j := by omega
    have e2 : 128 ≤ j := by omega
    have e3 : 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show ¬ j - 64 < 64 by omega, show ¬ j - 128 < 64 by omega,
      show ¬ j - 192 < 64 by omega, BitVec.getLsbD_of_ge P j (by omega)]

theorem poly_shift256 (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) 0) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero =>
      intro
      have : (0 : BitVec 256) = 0#256 := rfl
      simp [polyOf, this, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift256 b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

theorem poly_c64 : poly c64 = X ^ 63 + X ^ 62 + X ^ 57 := by
  have hb : ∀ j < 64, c64.getLsbD j = (j == 57 || j == 62 || j == 63) := by decide
  ext j
  rw [coeff_poly]
  simp only [coeff_add, coeff_X_pow]
  by_cases h : j < 64
  · rw [hb j h]
    by_cases h0 : j = 57
    · subst h0; decide
    by_cases h1 : j = 62
    · subst h1; decide
    by_cases h2 : j = 63
    · subst h2; decide
    simp [h0, h1, h2]
  · have : c64.getLsbD j = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have h' : j ≠ 57 ∧ j ≠ 62 ∧ j ≠ 63 := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2]

/-- OpenSSL's reduction is a Montgomery reduction by `X^128` modulo the reflected polynomial. -/
theorem montReduce_identity (P : BitVec 256) :
    ∃ Q : (ZMod 2)[X], Q.natDegree ≤ 127 ∧
      X ^ 128 * poly (montReduce P) = poly P +
        Q * (X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1) := by
  unfold montReduce
  simp only [Nat.reduceMul]
  generalize h0 : P.extractLsb' 0 64 = z0
  generalize h1 : P.extractLsb' 64 64 = z1
  generalize h2 : P.extractLsb' 128 64 = z2
  generalize h3 : P.extractLsb' 192 64 = z3
  rw [show (0xc200000000000000#64 : BitVec 64) = c64 from rfl]
  generalize hA : Arm64.polyMul 64 z0 c64 = A
  generalize hT : (z0 ++ z1 : BitVec 128) ^^^ A = Tm
  generalize hu : Tm.extractLsb' 0 64 = u
  generalize hh : Tm.extractLsb' 64 64 = th
  generalize hS : Arm64.polyMul 64 u c64 = S
  have eA := congrArg poly hA
  rw [poly_polyMul, poly_c64, poly_split128 A] at eA
  have eS := congrArg poly hS
  rw [poly_polyMul, poly_c64] at eS
  have eu : u = z1 ^^^ A.extractLsb' 0 64 := by
    rw [← hu, ← hT]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
    simp [hi]
  have eth : th = z0 ^^^ A.extractLsb' 64 64 := by
    rw [← hh, ← hT]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
    simp [hi, show ¬ 64 + i < 64 by omega, show 64 + i - 64 = i by omega]
  have pu := congrArg poly eu
  have pth := congrArg poly eth
  rw [poly_xor] at pu pth
  refine ⟨poly z0 + X ^ 64 * poly u, ?_, ?_⟩
  · have a1 := natDegree_poly z0
    have a2 := natDegree_poly u
    have a3 : (X ^ 64 : (ZMod 2)[X]).natDegree ≤ 64 := natDegree_X_pow_le 64
    have a4 := natDegree_mul_le (p := (X ^ 64 : (ZMod 2)[X])) (q := poly u)
    have a5 := natDegree_add_le (poly z0) (X ^ 64 * poly u)
    have a6 : max (poly z0).natDegree (X ^ 64 * poly u).natDegree ≤ 127 :=
      max_le (by omega) (by omega)
    omega
  · rw [poly_split256 P, h0, h1, h2, h3, poly_xor, poly_xor, poly_append, poly_append, ← eS]
    generalize poly (A.extractLsb' 0 64) = a0 at *
    generalize poly (A.extractLsb' 64 64) = a1 at *
    rw [pth, pu]
    generalize poly z0 = p0 at *
    generalize poly z1 = p1 at *
    generalize poly z2 = p2 at *
    generalize poly z3 = p3 at *
    linear_combination (norm := skip) eA * (X ^ 64)
    ring_nf
    simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

theorem montReduce_eq_mul (X' Y : BitVec 128) :
    montReduce (clmul X' (AesGcmDebian.twist Y)) = Sp80038D.mul X' Y := by
  obtain ⟨Q, hQ, h⟩ := montReduce_identity (clmul X' (AesGcmDebian.twist Y))
  rw [poly_clmul] at h
  exact bridge _ _ _ Q hQ h

end AesGcmDebian.M8
end
theorem solution (X Y : BitVec 128) :
    AesGcmDebian.montReduce (AesGcmDebian.clmul X (AesGcmDebian.twist Y)) =
      AesGcmDebian.Sp80038D.mul X Y :=
  AesGcmDebian.M8.montReduce_eq_mul X Y
