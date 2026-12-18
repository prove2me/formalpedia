-- Prove2me | solution 1 for DCPSim.section_III_C_xm
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:32:10.410858+00:00
-- url     : https://prove2.me/submissions/3aa59d3b-6642-4687-aaad-5cf8e9cbe6e6

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_a7.hex_38.Thm_DCPSim_theorem_A_1
import Theorems.hex_73.hex_91.Thm_DCPSim_corollary_A_1
import Theorems.hex_7d.hex_cd.Thm_DCPSim_theorem_A_4
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1
import Theorems.hex_88.hex_09.Thm_DCPSim_theorem_A_2
import Theorems.hex_21.hex_51.Thm_DCPSim_theorem_A_3
import Theorems.hex_e1.hex_82.Thm_DCPSim_lemma_3
import Theorems.hex_62.hex_b4.Thm_DCPSim_lemma_5
import Theorems.hex_10.hex_ff.Thm_DCPSim_theorem_5
import Theorems.hex_18.hex_21.Thm_DCPSim_theorem_6
import Definitions.hex_a5.hex_cc.Def_DCPSim_Circuit

open DCPSim

namespace P2M_thm7

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t
  decide

/-- `a ↦ 2a` from `ℤ₄` to `ℤ₈`. -/
def phi2 : ZMod 4 →+ ZMod 8 :=
  AddMonoidHom.mk' (fun a => 2 * ((a.val : ℕ) : ZMod 8)) (by decide)

/-- `a ↦ 4a` from `𝔽₂` to `ℤ₈`. -/
def phi4 : ZMod 2 →+ ZMod 8 :=
  AddMonoidHom.mk' (fun a => 4 * ((a.val : ℕ) : ZMod 8)) (by decide)

lemma phi2_apply (a : ZMod 4) : phi2 a = 2 * ((a.val : ℕ) : ZMod 8) := rfl

lemma phi4_apply (a : ZMod 2) : phi4 a = 4 * ((a.val : ℕ) : ZMod 8) := rfl

lemma bit_quad (s t : ZMod 2) :
    (4 : ZMod 8) * bitCast s * bitCast t = 2 * bitCast s + 2 * bitCast t - 2 * bitCast (s + t) := by
  revert s t
  decide

lemma bitCast_mul8 (u v : ZMod 2) : (bitCast (u * v) : ZMod 8) = bitCast u * bitCast v := by
  revert u v
  decide

lemma bitCast_add_two (s t : ZMod 2) :
    (2 : ZMod 8) * bitCast (s + t) = 2 * bitCast s + 2 * bitCast t - 4 * bitCast s * bitCast t := by
  revert s t
  decide

lemma bitCast_add_four (u v : ZMod 2) :
    (4 : ZMod 8) * bitCast (u + v) = 4 * bitCast u + 4 * bitCast v := by
  revert u v
  decide

lemma four_bitCast_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (4 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 4 * bitCast (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bitCast_add_four, ih]

/-- `2·[t₁ ⊕ ⋯ ⊕ t_k] = 2∑tᵢ − 2∑_{i ≠ j} tᵢtⱼ (mod 8)`. -/
lemma two_bitCast_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    (2 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 2 * bitCast (f i) -
      2 * ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then bitCast (f i) * bitCast (f j) else 0) := by
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih =>
      set B : ι → ZMod 8 := fun i => bitCast (f i) with hB
      have hQ : ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0) =
          ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then B i * B j else 0) +
            2 * ∑ j ∈ s, B a * B j := by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, if_neg (not_not.mpr rfl), zero_add]
        have e1 : ∀ i ∈ s, (∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0)) =
            B i * B a + ∑ j ∈ s, (if i ≠ j then B i * B j else 0) := by
          intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [Finset.sum_insert ha, if_pos hia]
        have e2 : (∑ j ∈ s, (if a ≠ j then B a * B j else 0)) = ∑ j ∈ s, B a * B j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have haj : a ≠ j := fun h => ha (h ▸ hj)
          rw [if_pos haj]
        rw [Finset.sum_congr rfl e1, e2, Finset.sum_add_distrib]
        have e3 : ∑ i ∈ s, B i * B a = ∑ j ∈ s, B a * B j :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [e3]
        ring
      have hlin : (4 : ZMod 8) * B a * bitCast (∑ i ∈ s, f i) = 4 * ∑ j ∈ s, B a * B j := by
        rw [mul_comm (4 : ZMod 8), mul_assoc, four_bitCast_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB]
        ring
      rw [Finset.sum_insert ha]
      show 2 * bitCast (f a + ∑ i ∈ s, f i) = ∑ i ∈ insert a s, 2 * B i -
        2 * ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0)
      rw [bitCast_add_two, ih, hQ, Finset.sum_insert ha]
      change 2 * B a + (∑ i ∈ s, 2 * B i - 2 * ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then B i * B j else 0)) -
        4 * B a * bitCast (∑ i ∈ s, f i) = _
      rw [hlin]
      ring

lemma two_val_add (a b : ZMod 4) :
    (2 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) = 2 * ((a.val : ℕ) : ZMod 8) + 2 * ((b.val : ℕ) : ZMod 8) := by
  revert a b
  decide

lemma four_val_add (a b : ZMod 2) :
    (4 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) = 4 * ((a.val : ℕ) : ZMod 8) + 4 * ((b.val : ℕ) : ZMod 8) := by
  revert a b
  decide

lemma two_val_nsmul (k : ℕ) (a : ZMod 4) :
    (2 : ZMod 8) * (((((k : ZMod 4) * a).val : ℕ) : ZMod 8)) =
      (k : ZMod 8) * (2 * ((a.val : ℕ) : ZMod 8)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, two_val_add, ih]
      ring

lemma four_val_nsmul (k : ℕ) (a : ZMod 2) :
    (4 : ZMod 8) * (((((k : ZMod 2) * a).val : ℕ) : ZMod 8)) =
      (k : ZMod 8) * (4 * ((a.val : ℕ) : ZMod 8)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, four_val_add, ih]
      ring

lemma sum_ne_eq {n : ℕ} (g : Fin n → Fin n → ZMod 8) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, (if i ≠ j then g i j else 0) = 2 * ∑ i, ∑ j, (if i < j then g i j else 0) := by
  have e1 : ∀ i j, (if i ≠ j then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos (ne_of_lt h), if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst h
      simp
    · rw [if_pos (ne_of_gt h), if_neg (not_lt.mpr h.le), if_pos h, zero_add]
  simp only [e1, Finset.sum_add_distrib]
  have e2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  rw [e2]
  ring

lemma cliff_zero {n : ℕ} (c : ZMod 8) : IsCliffordPP (fun _ : Bits n => c) :=
  ⟨c, 0, 0, fun x => by simp [bitCast]⟩

lemma cliff_add {n : ℕ} (f g : Bits n → ZMod 8) (hf : IsCliffordPP f) (hg : IsCliffordPP g) :
    IsCliffordPP (fun x => f x + g x) := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  obtain ⟨d₀', α', β', hg⟩ := hg
  refine ⟨d₀ + d₀', α + α', β + β', fun x => ?_⟩
  have k1 : (2 : ZMod 8) * ∑ i, (((α + α') i).val : ZMod 8) * bitCast (x i) =
      2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) +
        2 * ∑ i, ((α' i).val : ZMod 8) * bitCast (x i) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    have := two_val_add (α i) (α' i)
    linear_combination bitCast (x i) * this
  have k2 : (4 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((β + β') i j).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
      4 * ∑ i, ∑ j, (if i < j then ((β' i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := four_val_add (β i j) (β' i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  show f x + g x = _
  rw [hf x, hg x, k1, k2]
  ring

lemma cliff_smul {n : ℕ} (k : ℕ) (f : Bits n → ZMod 8) (hf : IsCliffordPP f) :
    IsCliffordPP (fun x => (k : ZMod 8) * f x) := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  refine ⟨k * d₀, fun i => (k : ZMod 4) * α i, fun i j => (k : ZMod 2) * β i j, fun x => ?_⟩
  have k1 : (2 : ZMod 8) * ∑ i, ((((k : ZMod 4) * α i)).val : ZMod 8) * bitCast (x i) =
      (k : ZMod 8) * (2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := two_val_nsmul k (α i)
    linear_combination bitCast (x i) * this
  have k2 : (4 : ZMod 8) * ∑ i, ∑ j, (if i < j then ((((k : ZMod 2) * β i j)).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      (k : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have := four_val_nsmul k (β i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  show (k : ZMod 8) * f x = _
  rw [hf x, k1, k2]
  ring

lemma cliff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Bits n → ZMod 8)
    (hF : ∀ i ∈ s, IsCliffordPP (F i)) : IsCliffordPP (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cliff_zero (n := n) 0
  | insert a s ha ih =>
      have h1 := cliff_add (F a) _ (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

lemma cliff_parity {n : ℕ} (u : Bits n) : IsCliffordPP (fun x => 2 * bitCast (dot u x)) := by
  classical
  refine ⟨0, fun i => bitCast (u i), fun i j => u i * u j, fun x => ?_⟩
  show 2 * bitCast (∑ i, u i * x i) = _
  rw [two_bitCast_sum]
  have e1 : ∀ i, (2 : ZMod 8) * bitCast (u i * x i) =
      2 * (((bitCast (u i) : ZMod 4).val : ℕ) : ZMod 8) * bitCast (x i) := by
    intro i
    generalize u i = a
    generalize x i = b
    revert a b
    decide
  have e2 := sum_ne_eq (fun i j => (bitCast (u i * x i) : ZMod 8) * bitCast (u j * x j))
    (fun i j => mul_comm _ _)
  rw [e2]
  have e3 : ∀ i j, (4 : ZMod 8) * (bitCast (u i * x i) * bitCast (u j * x j)) =
      4 * ((((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j)) := by
    intro i j
    generalize u i = a
    generalize u j = b
    generalize x i = c
    generalize x j = e
    revert a b c e
    decide
  rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ZMod 8)) (f := fun i =>
      ((bitCast (u i) : ZMod 4).val : ZMod 8) * bitCast (x i))]
  simp only [e1]
  have e4 : (2 : ZMod 8) * (2 * ∑ i, ∑ j, (if i < j then (bitCast (u i * x i) : ZMod 8) *
      bitCast (u j * x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) := by
    rw [← mul_assoc, show (2 : ZMod 8) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact e3 i j
    · ring
  rw [e4]
  have e5 : (4 : ZMod 8) = -4 := by decide
  conv_lhs => rw [show ∀ a b : ZMod 8, a - b = a + (-1) * b from fun a b => by ring]
  rw [show (-1 : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then
      (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) by
    rw [← mul_assoc, show (-1 : ZMod 8) * 4 = 4 by decide]]
  ring

lemma dot_eb {n : ℕ} (i : Fin n) (x : Bits n) : dot (eb i) x = x i := by
  unfold dot eb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma dot_add_left {n : ℕ} (u v x : Bits n) : dot (u + v) x = dot u x + dot v x := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ omega8_prim.pow_eq_one).symm

lemma w8_inj {a b : ZMod 8} (h : w8 a = w8 b) : a = b := by
  unfold w8 at h
  exact ZMod.val_injective 8 (omega8_prim.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

lemma w8_zero : w8 0 = 1 := by simp [w8]

lemma w8_mul_conj (a : ZMod 8) : w8 a * (starRingEnd ℂ) (w8 a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_w8]
  simp

lemma conj_w8 (a : ZMod 8) : (starRingEnd ℂ) (w8 a) = w8 (-a) := by
  have h1 := w8_mul_conj a
  have h2 : w8 a * w8 (-a) = 1 := by rw [← w8_add, add_neg_cancel, w8_zero]
  have hne : w8 a ≠ 0 := by
    intro h; have := norm_w8 a; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma I_pow_eq_w8 (k : ℕ) : Complex.I ^ k = w8 (2 * (k : ZMod 8)) := by
  unfold w8
  rw [← ω8_sq, ← pow_mul]
  rw [pow_eq_pow_mod _ omega8_prim.pow_eq_one]
  congr 1
  rw [ZMod.val_mul, ZMod.val_natCast]
  have : (2 : ZMod 8).val = 2 := rfl
  rw [this]
  omega

lemma neg_one_pow_eq_w8 (t : ZMod 2) : (-1 : ℂ) ^ t.val = w8 (4 * bitCast t) := by
  rcases zmod2_cases t with rfl | rfl
  · simp [w8, bitCast]
  · have h4 : ((4 : ZMod 8) * bitCast (1 : ZMod 2)).val = 4 := by decide
    unfold w8
    rw [h4]
    have : ω8 ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ω8_sq, Complex.I_sq]
    rw [this, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma neg_one_pow_add (s t : ZMod 2) :
    (-1 : ℂ) ^ (s + t).val = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ t.val := by
  rw [ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

lemma Xs_apply {n : ℕ} (a : Bits n) (y z : Bits n) : Xs a y z = if y = z + a then 1 else 0 := rfl

lemma exp_mul_conj (θ : ℝ) :
    Complex.exp (θ * Complex.I) * (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

lemma w8_ne_zero (a : ZMod 8) : w8 a ≠ 0 := by
  intro h
  have := norm_w8 a
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma ω8_pow_four : ω8 ^ 4 = -1 := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma w8_four_bitCast (μ : ZMod 2) : w8 (4 * bitCast μ) = (-1 : ℂ) ^ μ.val := by
  rcases zmod2_cases μ with rfl | rfl
  · have h0 : ((4 : ZMod 8) * bitCast (0 : ZMod 2)).val = 0 := by decide
    simp only [w8]
    rw [h0, ZMod.val_zero, pow_zero, pow_zero]
  · have h4 : ((4 : ZMod 8) * bitCast (1 : ZMod 2)).val = 4 := by decide
    simp only [w8]
    rw [h4, ω8_pow_four, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma neg_one_pow_inj (a b : ZMod 2) (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · rw [ZMod.val_zero, h1] at h
    norm_num at h
  · rw [ZMod.val_zero, h1] at h
    norm_num at h
  · rfl

lemma vnorm_smul {n : ℕ} (a : ℂ) (ψ : Bits n → ℂ) : vnorm (a • ψ) = ‖a‖ * vnorm ψ := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma sum_indicator_const {n : ℕ} (T : Set (Bits n)) (r : ℝ) :
    ∑ y, T.indicator (fun _ => r) y = (T.ncard : ℝ) * r := by
  classical
  simp only [Set.indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Set.filter_mem_univ_eq_toFinset, Set.ncard_eq_toFinset_card']

lemma vnorm_ppVec {n : ℕ} (T : Set (Bits n)) (hT : T.Nonempty) (q : Bits n → ZMod 8) :
    vnorm (ppVec T q) = 1 := by
  unfold vnorm ppVec
  have hN : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hT
  have h : ∀ y, ‖T.indicator (fun x => ((Real.sqrt (T.ncard : ℝ))⁻¹ : ℂ) * w8 (q x)) y‖ ^ 2 =
      T.indicator (fun _ => ((T.ncard : ℝ))⁻¹) y := by
    intro y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_mul, norm_w8, mul_one, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
      ring
  simp_rw [h]
  rw [sum_indicator_const, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), Real.sqrt_one]

lemma third_add_four {n : ℕ} (p : Bits n → ZMod 8) (hp : IsThirdOrderPP p) (μ c : ZMod 2)
    (z : Bits n) :
    IsThirdOrderPP (fun y => p y + 4 * bitCast μ * bitCast (dot z y + c)) := by
  obtain ⟨d, a, b, cc, h⟩ := hp
  refine ⟨d + 4 * bitCast μ * bitCast c, fun i => a i + 4 * bitCast μ * bitCast (z i), b, cc, ?_⟩
  intro x
  have h1 : (4 : ZMod 8) * bitCast (dot z x + c) =
      (∑ i, 4 * (bitCast (z i) * bitCast (x i))) + 4 * bitCast c := by
    rw [bitCast_add_four]
    unfold dot
    rw [four_bitCast_sum]
    simp only [bitCast_mul8]
  have key : (4 : ZMod 8) * bitCast μ * bitCast (dot z x + c) =
      4 * bitCast μ * bitCast c + ∑ i, 4 * bitCast μ * bitCast (z i) * bitCast (x i) := by
    rw [show (4 : ZMod 8) * bitCast μ * bitCast (dot z x + c) =
      bitCast μ * (4 * bitCast (dot z x + c)) by ring, h1, mul_add, Finset.mul_sum]
    have e : ∀ i, (bitCast μ : ZMod 8) * (4 * (bitCast (z i) * bitCast (x i))) =
        4 * bitCast μ * bitCast (z i) * bitCast (x i) := fun i => by ring
    simp only [e]
    ring
  simp only [h x, key, add_mul, Finset.sum_add_distrib]
  ring

/-- `π(U)` is the `X` part of a normal form of the DCP operator `U`. -/
lemma piX_spec {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U = nfOp k s M (piX U) := by
  obtain ⟨p, hp, _⟩ := proposition_2 U hU
  have hex : ∃ x : Bits n, ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
      (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M x :=
    ⟨p.2.2.2, p.1, p.2.1, p.2.2.1, hp.1, hp.2⟩
  exact Classical.epsilon_spec hex

lemma piX_eq {n : ℕ} (U : Mat n) (hU : IsDCP U) (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Bits n) (hM : IsSymZD M)
    (h : U = nfOp k s M x) : piX U = x := by
  obtain ⟨k', s', M', hM', h'⟩ := piX_spec U hU
  obtain ⟨p, _, huniq⟩ := proposition_2 U hU
  have e1 := huniq (k', s', M', piX U) ⟨hM', h'⟩
  have e2 := huniq (k, s, M, x) ⟨hM, h⟩
  exact congrArg (fun p : ZMod 8 × (Fin n → ZMod 4) × Matrix (Fin n) (Fin n) (ZMod 2) × Bits n =>
    p.2.2.2) (e1.trans e2.symm)

lemma isSymZD_add {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h₁ : IsSymZD M₁)
    (h₂ : IsSymZD M₂) : IsSymZD (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun i => by rw [Matrix.add_apply, h₁.2 i, h₂.2 i, add_zero]⟩

/-- `π` is additive on DCP operators (Proposition D.1). -/
lemma piX_mul {n : ℕ} (U V : Mat n) (hU : IsDCP U) (hV : IsDCP V) (hUV : IsDCP (U * V)) :
    piX (U * V) = piX U + piX V := by
  obtain ⟨k₁, s₁, M₁, hM₁, h₁⟩ := piX_spec U hU
  obtain ⟨k₂, s₂, M₂, hM₂, h₂⟩ := piX_spec V hV
  have hprod := ((proposition_D_1 (n := n)).2 k₁ k₂ s₁ s₂ M₁ M₂ (piX U) (piX V) hM₁ hM₂).1
  have e : U * V = nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ (piX U)).val : ZMod 8))
      (fun i => s₁ i + s₂ i * (1 - 2 * bitCast ((piX U) i)) + 2 * bitCast ((M₂.mulVec (piX U)) i))
      (M₁ + M₂) (piX U + piX V) := by
    conv_lhs => rw [h₁, h₂]
    exact hprod
  exact piX_eq (U * V) hUV _ _ _ _ (isSymZD_add hM₁ hM₂) e

lemma Dsm_mulVec {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (φ : Bits n → ℂ) (y : Bits n) :
    (Dsm s M).mulVec φ y = Complex.I ^ (phiSM s M y).val * φ y := by
  have hD := (proposition_D_1 (n := n)).1 s M hM
  have hentry : ∀ v, Dsm s M y v = if y = v then Complex.I ^ (phiSM s M v).val else 0 := by
    intro v
    have h1 := congrFun (hD v) y
    simp only [ket, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The action of a normal form on a vector. -/
lemma nfOp_mulVec {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (nfOp k s M x).mulVec ψ y = w8 k * (Complex.I ^ (phiSM s M y).val * ψ (y + x)) := by
  unfold nfOp
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Dsm_mulVec s M hM,
    Xs_mulVec]

lemma mulVec_ket_apply {n : ℕ} (A : Mat n) (z y : Bits n) : A.mulVec (ket z) y = A y z := by
  simp [ket, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The image of a basis vector under a normal form. -/
lemma nfOp_ket {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (w x : Bits n) :
    (nfOp k s M w).mulVec (ket x) =
      (w8 k * Complex.I ^ (phiSM s M (x + w)).val) • ket (x + w) := by
  funext y
  rw [nfOp_mulVec k s M hM, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x + w
  · subst hy
    simp [ket, Pi.single_apply, add_assoc, add_self_bits, mul_assoc]
  · have h1 : ¬ y + w = x := by
      intro h
      apply hy
      rw [← h, add_assoc, add_self_bits, add_zero]
    simp [ket, Pi.single_apply, h1, hy]


/-! ### DCP operators -/

lemma isDCP_mul {n : ℕ} {U V : Mat n} (hU : IsDCP U) (hV : IsDCP V) : IsDCP (U * V) := by
  obtain ⟨u, hu, rfl⟩ := hU
  obtain ⟨v, hv, rfl⟩ := hV
  exact ⟨u * v, (DCPGroup n).mul_mem hu hv, Units.val_mul u v⟩

lemma isDCP_one {n : ℕ} : IsDCP (1 : Mat n) := ⟨1, (DCPGroup n).one_mem, rfl⟩

lemma isDCP_pow {n : ℕ} {U : Mat n} (hU : IsDCP U) (k : ℕ) : IsDCP (U ^ k) := by
  induction k with
  | zero => simpa using isDCP_one
  | succ k ih =>
      rw [pow_succ]
      exact isDCP_mul ih hU

lemma isDCP_of_gen {n : ℕ} (U : Mat n) (hU : U ∈ dcpGens n) (hunit : IsUnit U) : IsDCP U :=
  ⟨hunit.unit, Subgroup.subset_closure (show ((hunit.unit : (Mat n)ˣ) : Mat n) ∈ dcpGens n from hU),
    rfl⟩

lemma isDCP_list_prod {n : ℕ} (l : List (Mat n)) (h : ∀ U ∈ l, IsDCP U) : IsDCP l.prod := by
  induction l with
  | nil => simpa using isDCP_one
  | cons a l ih =>
      rw [List.prod_cons]
      exact isDCP_mul (h a (by simp)) (ih fun U hU => h U (by simp [hU]))

lemma isDCP_Sq {n : ℕ} (i : Fin n) : IsDCP (Sq i) := by
  apply isDCP_of_gen _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  unfold Sq
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro x
  rw [isUnit_iff_ne_zero]
  split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

lemma isDCP_CZ {n : ℕ} (i j : Fin n) (hij : i ≠ j) : IsDCP (CZ i j) := by
  apply isDCP_of_gen _ (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
  unfold CZ
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro x
  rw [isUnit_iff_ne_zero]
  split_ifs
  · exact neg_ne_zero.mpr one_ne_zero
  · exact one_ne_zero

lemma isDCP_omega {n : ℕ} : IsDCP (ω8 • (1 : Mat n)) := by
  apply isDCP_of_gen _ (Or.inl rfl)
  have hne : ω8 ≠ 0 := by
    intro h
    have := norm_ω8
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [Matrix.smul_one_eq_diagonal, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro _
  exact isUnit_iff_ne_zero.mpr hne

lemma isDCP_w8_smul {n : ℕ} (k : ZMod 8) {U : Mat n} (hU : IsDCP U) : IsDCP (w8 k • U) := by
  have e : w8 k • U = (ω8 • (1 : Mat n)) ^ k.val * U := by
    rw [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
    rfl
  rw [e]
  exact isDCP_mul (isDCP_pow isDCP_omega _) hU

lemma isDCP_Dsm {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsDCP (Dsm s M) := by
  unfold Dsm
  apply isDCP_mul
  · apply isDCP_list_prod
    intro U hU
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
    exact isDCP_pow (isDCP_Sq i) _
  · apply isDCP_list_prod
    intro U hU
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
    have hlt : p.1 < p.2 := by
      simp only [pairsLex, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
        List.mem_finRange, true_and] at hp
      obtain ⟨a, b, hab, rfl⟩ := hp
      exact hab
    exact isDCP_pow (isDCP_CZ p.1 p.2 (ne_of_lt hlt)) _

lemma Xs_zero {n : ℕ} : Xs (0 : Bits n) = 1 := by
  ext y z
  simp [Xs, Matrix.one_apply]

/-! ### Closure properties of third-order phase polynomials -/

lemma third_add {n : ℕ} (f g : Bits n → ZMod 8) (hf : IsThirdOrderPP f) (hg : IsThirdOrderPP g) :
    IsThirdOrderPP (fun x => f x + g x) := by
  obtain ⟨d, a, b, c, hf⟩ := hf
  obtain ⟨d', a', b', c', hg⟩ := hg
  refine ⟨d + d', a + a', b + b', c + c', fun x => ?_⟩
  have k1 : ∑ i, (a + a') i * bitCast (x i) =
      ∑ i, a i * bitCast (x i) + ∑ i, a' i * bitCast (x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    ring
  have k2 : (2 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((b + b') i j).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      2 * ∑ i, ∑ j, (if i < j then ((b i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
      2 * ∑ i, ∑ j, (if i < j then ((b' i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := two_val_add (b i j) (b' i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  have k3 : (4 : ZMod 8) * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then (((c + c') i j l).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) * bitCast (x l) else 0) =
      4 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then ((c i j l).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) * bitCast (x l) else 0) +
      4 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then ((c' i j l).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) * bitCast (x l) else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := four_val_add (c i j l) (c' i j l)
      linear_combination bitCast (x i) * bitCast (x j) * bitCast (x l) * this
    · ring
  show f x + g x = _
  rw [hf x, hg x, k1, k2, k3]
  ring

lemma third_of_cliff {n : ℕ} (f : Bits n → ZMod 8) (hf : IsCliffordPP f) : IsThirdOrderPP f := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  refine ⟨d₀, fun i => 2 * ((α i).val : ZMod 8), fun i j => 2 * ((β i j).val : ZMod 4), 0,
    fun x => ?_⟩
  rw [hf x]
  have k1 : ∑ i, 2 * ((α i).val : ZMod 8) * bitCast (x i) =
      2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have k2 : (2 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((2 * ((β i j).val : ZMod 4))).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have h : ∀ t : ZMod 2, (2 : ZMod 8) * (((2 * ((t.val : ℕ) : ZMod 4)).val : ℕ) : ZMod 8) =
          4 * ((t.val : ℕ) : ZMod 8) := by decide
      have := h (β i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  rw [k1, k2]
  simp

lemma third_const {n : ℕ} (c : ZMod 8) : IsThirdOrderPP (fun _ : Bits n => c) :=
  third_of_cliff _ (cliff_zero c)

lemma third_smul {n : ℕ} (k : ℕ) (f : Bits n → ZMod 8) (hf : IsThirdOrderPP f) :
    IsThirdOrderPP (fun x => (k : ZMod 8) * f x) := by
  induction k with
  | zero => simpa using third_const (n := n) 0
  | succ k ih =>
      have := third_add _ _ ih hf
      simpa [add_mul] using this

lemma third_shift {n : ℕ} (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (x : Bits n) :
    IsThirdOrderPP (fun y => q (y + x)) := by
  have hq3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
  have hcomp := corollary_A_1 3 (by norm_num) q hq3 (1 : Matrix (Fin n) (Fin n) (ZMod 2)) x
  have h := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp hcomp
  simpa [Matrix.one_mulVec] using h

/-- The `ℤ₈` lift `2φ_{s,M}` of the phases of `D(s, M)`. -/
lemma phi2_phiSM {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (y : Bits n) :
    2 * ((phiSM s M y).val : ZMod 8) = 2 * ∑ a, ((s a).val : ZMod 8) * bitCast (y a) +
      4 * ∑ a, ∑ b, (if a < b then ((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b)
        else 0) := by
  rw [← phi2_apply]
  unfold phiSM
  rw [map_add, map_sum, two_mul (∑ a, ∑ b, _), map_add, map_sum]
  have e1 : ∀ a, phi2 (s a * bitCast (y a)) = 2 * ((s a).val : ZMod 8) * bitCast (y a) := by
    intro a
    rw [phi2_apply]
    generalize s a = u
    generalize y a = v
    revert u v
    decide
  have e2 : ∀ a, phi2 (∑ b, (if a < b then bitCast (M a b) * bitCast (y a) * bitCast (y b) else 0)) =
      ∑ b, (if a < b then 2 * (((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b)) else 0) := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [phi2_apply]
      generalize M a b = u
      generalize y a = v
      generalize y b = w
      revert u v w
      decide
    · simp
  have e3 : ∀ a, (∑ b, (if a < b then 2 * (((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b))
      else 0)) = 2 * ∑ b, (if a < b then ((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b)
      else 0) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have h1 : ∑ a, 2 * ((s a).val : ZMod 8) * bitCast (y a) =
      2 * ∑ a, ((s a).val : ZMod 8) * bitCast (y a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp only [e1, e2, e3]
  rw [← Finset.mul_sum, h1]
  ring

lemma cliff_phiSM {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsCliffordPP (fun y => 2 * ((phiSM s M y).val : ZMod 8)) :=
  ⟨0, s, M, fun y => by
    show 2 * ((phiSM s M y).val : ZMod 8) = _
    rw [phi2_phiSM, zero_add]⟩


/-! ### Phase-polynomial states -/

open Classical in
lemma pp_apply {n : ℕ} (T : Set (Bits n)) (p : Bits n → ZMod 8) (θ : ℝ) (y : Bits n) :
    (Complex.exp (θ * Complex.I) • ppVec T p) y = if y ∈ T then
      Complex.exp (θ * Complex.I) * ((Real.sqrt (T.ncard : ℝ))⁻¹ : ℂ) * w8 (p y) else 0 := by
  rw [Pi.smul_apply, smul_eq_mul, ppVec]
  by_cases hy : y ∈ T
  · rw [Set.indicator_of_mem hy, if_pos hy, mul_assoc]
  · rw [Set.indicator_of_notMem hy, if_neg hy, mul_zero]

lemma vnorm_pp {n : ℕ} (T : Set (Bits n)) (hT : T.Nonempty) (p : Bits n → ZMod 8) (θ : ℝ) :
    vnorm (Complex.exp (θ * Complex.I) • ppVec T p) = 1 := by
  rw [vnorm_smul, Complex.norm_exp_ofReal_mul_I, vnorm_ppVec _ hT, one_mul]

lemma normalize_pos_smul {n : ℕ} (lam : ℝ) (hlam : 0 < lam) (v : Bits n → ℂ) (hv : vnorm v = 1) :
    DCPSim.normalize ((lam : ℂ) • v) = v := by
  rw [DCPSim.normalize, vnorm_smul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam.le,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast hlam.ne'), one_smul]

lemma pauliProj_X_apply {n : ℕ} (m : Bits n) (μ : ZMod 2) (φ : Bits n → ℂ) (y : Bits n) :
    (pauliProj (Xs m) μ).mulVec φ y = (1 / 2 : ℂ) * (φ y + (-1 : ℂ) ^ μ.val * φ (y + m)) := by
  rw [pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Xs_mulVec]

lemma dot_add {n : ℕ} (z x y : Bits n) : dot z (x + y) = dot z x + dot z y := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

lemma dot_smul {n : ℕ} (u : Bits n) (c : ZMod 2) (v : Bits n) : dot u (c • v) = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_sub {n : ℕ} (u a b : Bits n) : dot u (a - b) = dot u a - dot u b := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- The level set `{y : f y = μ}` of an affine Boolean function, as an affine subspace. -/
def levelSet {n : ℕ} (u : Bits n) (c μ : ZMod 2) : AffineSubspace (ZMod 2) (Bits n) where
  carrier := {y | c + dot u y = μ}
  smul_vsub_vadd_mem' := by
    intro a p1 p2 p3 h1 h2 h3
    simp only [Set.mem_setOf_eq] at h1 h2 h3 ⊢
    rw [vsub_eq_sub, vadd_eq_add, dot_add, dot_smul, dot_sub]
    linear_combination a * h1 - a * h2 + h3

lemma mem_levelSet {n : ℕ} (u : Bits n) (c μ : ZMod 2) (y : Bits n) :
    y ∈ levelSet u c μ ↔ c + dot u y = μ := Iff.rfl

lemma mem_T_add {n : ℕ} (T : AffineSubspace (ZMod 2) (Bits n)) (m : Bits n) (hm : m ∈ T.direction)
    (y : Bits n) : y + m ∈ T ↔ y ∈ T := by
  constructor
  · intro h
    have := AffineSubspace.vadd_mem_of_mem_direction hm h
    rwa [vadd_eq_add, show m + (y + m) = y by rw [add_comm, add_assoc, add_self_bits, add_zero]]
      at this
  · intro h
    have := AffineSubspace.vadd_mem_of_mem_direction hm h
    rwa [vadd_eq_add, add_comm] at this

lemma cliff_two_affine {n : ℕ} (h : Bits n → ZMod 2) (hh : IsAffineF2 h) :
    IsCliffordPP (fun y => 2 * bitCast (h y)) := by
  obtain ⟨c, u, hcu⟩ := hh
  have e : (fun y => (2 : ZMod 8) * bitCast (h y)) =
      fun y => 2 * bitCast c + (((((1 : ZMod 8) + 6 * bitCast c).val : ℕ) : ZMod 8)) *
        (2 * bitCast (dot u y)) := by
    funext y
    rw [hcu y]
    generalize dot u y = t
    clear hcu
    revert c t
    decide
  rw [e]
  exact cliff_add _ _ (cliff_zero _) (cliff_smul _ _ (cliff_parity u))

/-- The action of a normal form on a phase-polynomial state. -/
lemma nf_pp {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (T : AffineSubspace (ZMod 2) (Bits n)) (x₀ : Bits n)
    (hx₀ : x₀ ∈ T) (p : Bits n → ZMod 8) (θ : ℝ) :
    (nfOp k s M x).mulVec (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) =
      Complex.exp (θ * Complex.I) • ppVec ((AffineSubspace.mk' (x₀ + x) T.direction :
        AffineSubspace (ZMod 2) (Bits n)) : Set (Bits n))
        (fun y => k + 2 * ((phiSM s M y).val : ZMod 8) + p (y + x)) := by
  set T' : AffineSubspace (ZMod 2) (Bits n) := AffineSubspace.mk' (x₀ + x) T.direction with hT'
  have hmem : ∀ y, y ∈ T' ↔ y + x ∈ T := by
    intro y
    rw [hT', AffineSubspace.mem_mk', vsub_eq_sub,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ (y + x), vsub_eq_sub]
    have : y - (x₀ + x) = y + x - x₀ := by
      have hx : -x = x := neg_eq_of_add_eq_zero_left (add_self_bits x)
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (y - x₀) x, hx]
      abel
    rw [this]
  have himg : (T' : Set (Bits n)) = (fun z => z + x) '' (T : Set (Bits n)) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_image]
    rw [hmem]
    constructor
    · intro h
      exact ⟨y + x, h, by rw [add_assoc, add_self_bits, add_zero]⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [add_assoc, add_self_bits, add_zero]
  have hcard : (T' : Set (Bits n)).ncard = (T : Set (Bits n)).ncard := by
    rw [himg]
    exact Set.ncard_image_of_injective _ (add_left_injective x)
  funext y
  rw [nfOp_mulVec k s M hM, pp_apply, pp_apply, hcard]
  by_cases hy : y + x ∈ T
  · rw [if_pos (show y + x ∈ (T : Set (Bits n)) from hy),
      if_pos (show y ∈ (T' : Set (Bits n)) from (hmem y).mpr hy), w8_add, w8_add,
      I_pow_eq_w8]
    ring
  · rw [if_neg (show y + x ∉ (T : Set (Bits n)) from hy),
      if_neg (show y ∉ (T' : Set (Bits n)) from fun h => hy ((hmem y).mp h))]
    ring


lemma ω8_eq : ω8 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

lemma half_identity (μ t : ZMod 2) :
    (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * w8 (2 + 4 * bitCast t)) =
      ((Real.sqrt 2)⁻¹ : ℂ) * w8 (1 - 2 * bitCast (μ + t)) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI2 : ω8 ^ 2 = Complex.I := ω8_sq
  have w1 : w8 1 = ω8 := by
    show ω8 ^ (1 : ZMod 8).val = ω8
    rw [show (1 : ZMod 8).val = 1 from rfl, pow_one]
  have w2 : w8 2 = Complex.I := by
    rw [show (2 : ZMod 8) = 2 * ((1 : ℕ) : ZMod 8) by norm_num, ← I_pow_eq_w8, pow_one]
  have w6 : w8 6 = -Complex.I := by
    rw [show (6 : ZMod 8) = 2 * ((3 : ℕ) : ZMod 8) by decide, ← I_pow_eq_w8]
    rw [pow_succ, Complex.I_sq]
    ring
  have w7 : w8 7 = ω8 * (-Complex.I) := by
    rw [show (7 : ZMod 8) = 1 + 6 by decide, w8_add, w1, w6]
  rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
  · rw [show (2 : ZMod 8) + 4 * bitCast (0 : ZMod 2) = 2 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((0 : ZMod 2) + 0) = 1 by decide, w2, w1, ω8_eq]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    push_cast
    field_simp
    try linear_combination Complex.I_sq
  · rw [show (2 : ZMod 8) + 4 * bitCast (1 : ZMod 2) = 6 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((0 : ZMod 2) + 1) = 7 by decide, w6, w7, ω8_eq]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    push_cast
    field_simp
    try linear_combination Complex.I_sq
  · rw [show (2 : ZMod 8) + 4 * bitCast (0 : ZMod 2) = 2 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((1 : ZMod 2) + 0) = 7 by decide, w2, w7, ω8_eq]
    simp only [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    push_cast
    field_simp
    try linear_combination Complex.I_sq
  · rw [show (2 : ZMod 8) + 4 * bitCast (1 : ZMod 2) = 6 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((1 : ZMod 2) + 1) = 1 by decide, w6, w1, ω8_eq]
    simp only [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    push_cast
    field_simp
    try linear_combination Complex.I_sq


lemma two_dot_eq {n : ℕ} (u x : Bits n) : (2 : ZMod 8) * bitCast (dot u x) =
    0 + 2 * ∑ i, (((bitCast (u i) : ZMod 4)).val : ZMod 8) * bitCast (x i) +
      4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) *
        bitCast (x j) else 0) := by
  show 2 * bitCast (∑ i, u i * x i) = _
  rw [two_bitCast_sum]
  have e1 : ∀ i, (2 : ZMod 8) * bitCast (u i * x i) =
      2 * (((bitCast (u i) : ZMod 4).val : ℕ) : ZMod 8) * bitCast (x i) := by
    intro i
    generalize u i = a
    generalize x i = b
    revert a b
    decide
  have e2 := sum_ne_eq (fun i j => (bitCast (u i * x i) : ZMod 8) * bitCast (u j * x j))
    (fun i j => mul_comm _ _)
  rw [e2]
  have e3 : ∀ i j, (4 : ZMod 8) * (bitCast (u i * x i) * bitCast (u j * x j)) =
      4 * ((((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j)) := by
    intro i j
    generalize u i = a
    generalize u j = b
    generalize x i = c
    generalize x j = e
    revert a b c e
    decide
  rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ZMod 8)) (f := fun i =>
      ((bitCast (u i) : ZMod 4).val : ZMod 8) * bitCast (x i))]
  simp only [e1]
  have e4 : (2 : ZMod 8) * (2 * ∑ i, ∑ j, (if i < j then (bitCast (u i * x i) : ZMod 8) *
      bitCast (u j * x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) := by
    rw [← mul_assoc, show (2 : ZMod 8) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact e3 i j
    · ring
  rw [e4]
  have e5 : (4 : ZMod 8) = -4 := by decide
  conv_lhs => rw [show ∀ a b : ZMod 8, a - b = a + (-1) * b from fun a b => by ring]
  rw [show (-1 : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then
      (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) by
    rw [← mul_assoc, show (-1 : ZMod 8) * 4 = 4 by decide]]
  ring

/-- The diagonal gate `diag(ω₈^{1 - 2[t₀ ⊕ ⟨u, y⟩]})` is a DCP operator. -/
lemma diag_dcp {n : ℕ} (u : Bits n) (t₀ : ZMod 2) :
    IsDCP (Matrix.diagonal (fun y => w8 (1 - 2 * bitCast (t₀ + dot u y)))) := by
  set s₀ : Fin n → ZMod 4 := fun a => bitCast (u a) with hs₀
  set M₀ : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun a b => if a = b then 0 else u a * u b
    with hM₀def
  have hM₀ : IsSymZD M₀ := by
    refine ⟨?_, fun i => by simp [hM₀def]⟩
    ext a b
    simp only [hM₀def, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), mul_comm]
  have hsum : ∀ y : Bits n, ∑ a, ∑ b, (if a < b then ((M₀ a b).val : ZMod 8) * bitCast (y a) *
      bitCast (y b) else 0) = ∑ a, ∑ b, (if a < b then (((u a * u b).val : ℕ) : ZMod 8) *
      bitCast (y a) * bitCast (y b) else 0) := by
    intro y
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp only [hM₀def, Matrix.of_apply, if_neg (ne_of_lt h)]
    · rfl
  have key : ∀ y, 2 * bitCast (dot u y) = 2 * ((phiSM s₀ M₀ y).val : ZMod 8) := by
    intro y
    rw [two_dot_eq, phi2_phiSM, zero_add, hsum]
  have keyneg : ∀ y, -(2 * bitCast (dot u y)) = 2 * ((phiSM (-s₀) M₀ y).val : ZMod 8) := by
    intro y
    rw [two_dot_eq, phi2_phiSM, zero_add, hsum]
    have hneg : ∀ a : ZMod 4, (2 : ZMod 8) * (((-a).val : ℕ) : ZMod 8) =
        -(2 * ((a.val : ℕ) : ZMod 8)) := by decide
    have e1 : (2 : ZMod 8) * ∑ a, (((-s₀) a).val : ZMod 8) * bitCast (y a) =
        -(2 * ∑ a, ((s₀ a).val : ZMod 8) * bitCast (y a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.neg_apply]
      have := hneg (s₀ a)
      linear_combination bitCast (y a) * this
    rw [e1]
    simp only [hs₀]
    have h8 : ∀ z : ZMod 8, 4 * z = -(4 * z) := by decide
    have h8' := h8 (∑ a, ∑ b, (if a < b then (((u a * u b).val : ℕ) : ZMod 8) * bitCast (y a) *
      bitCast (y b) else 0))
    linear_combination (-1 : ZMod 8) * h8'
  have hent : ∀ (k : ZMod 8) (s : Fin n → ZMod 4) (y z : Bits n),
      (w8 k • Dsm s M₀) y z = if y = z then w8 (k + 2 * ((phiSM s M₀ y).val : ZMod 8)) else 0 := by
    intro k s y z
    rw [Matrix.smul_apply, smul_eq_mul, ← mulVec_ket_apply (Dsm s M₀) z y, Dsm_mulVec s M₀ hM₀, ket,
      Pi.single_apply]
    split_ifs
    · rw [mul_one, w8_add, I_pow_eq_w8]
    · simp
  rcases zmod2_cases t₀ with rfl | rfl
  · have e : Matrix.diagonal (fun y => w8 (1 - 2 * bitCast ((0 : ZMod 2) + dot u y))) =
        w8 1 • Dsm (-s₀) M₀ := by
      ext y z
      rw [hent, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        rw [← keyneg, zero_add]
        ring_nf
      · rfl
    rw [e]
    exact isDCP_w8_smul _ (isDCP_Dsm _ _)
  · have e : Matrix.diagonal (fun y => w8 (1 - 2 * bitCast ((1 : ZMod 2) + dot u y))) =
        w8 (-1) • Dsm s₀ M₀ := by
      ext y z
      rw [hent, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        rw [← key]
        congr 1
        generalize dot u y = t
        revert t
        decide
      · rfl
    rw [e]
    exact isDCP_w8_smul _ (isDCP_Dsm _ _)


/-! ### Diagonal phase gates -/

/-- `diag(ω₈^{f(y)})` is a DCP operator. -/
def DiagDCP {n : ℕ} (f : Bits n → ZMod 8) : Prop := IsDCP (Matrix.diagonal (fun y => w8 (f y)))

lemma diagDCP_add {n : ℕ} {f g : Bits n → ZMod 8} (hf : DiagDCP f) (hg : DiagDCP g) :
    DiagDCP (fun y => f y + g y) := by
  unfold DiagDCP at *
  have e : Matrix.diagonal (fun y => w8 (f y + g y)) =
      Matrix.diagonal (fun y => w8 (f y)) * Matrix.diagonal (fun y => w8 (g y)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext y
    rw [w8_add]
  rw [e]
  exact isDCP_mul hf hg

lemma diagDCP_const {n : ℕ} (c : ZMod 8) : DiagDCP (fun _ : Bits n => c) := by
  unfold DiagDCP
  rw [← Matrix.smul_one_eq_diagonal]
  exact isDCP_w8_smul c isDCP_one

lemma diagDCP_nsmul {n : ℕ} (k : ℕ) {f : Bits n → ZMod 8} (hf : DiagDCP f) :
    DiagDCP (fun y => (k : ZMod 8) * f y) := by
  induction k with
  | zero => simpa using diagDCP_const (n := n) 0
  | succ k ih =>
      have := diagDCP_add ih hf
      simpa [add_mul] using this

lemma diagDCP_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Bits n → ZMod 8)
    (hF : ∀ i ∈ s, DiagDCP (F i)) : DiagDCP (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using diagDCP_const (n := n) 0
  | insert a s ha ih =>
      have h1 := diagDCP_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

lemma diag_eq_dsm {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) :
    Matrix.diagonal (fun y => w8 (2 * ((phiSM s M y).val : ZMod 8))) = Dsm s M := by
  ext y z
  rw [Matrix.diagonal_apply, ← mulVec_ket_apply (Dsm s M) z y, Dsm_mulVec s M hM, ket,
    Pi.single_apply]
  split_ifs with h
  · subst h
    rw [mul_one, I_pow_eq_w8]
  · rw [mul_zero]

lemma diagDCP_parity {n : ℕ} (u : Bits n) : DiagDCP (fun y => 2 * bitCast (dot u y)) := by
  set s₀ : Fin n → ZMod 4 := fun a => bitCast (u a) with hs₀
  set M₀ : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun a b => if a = b then 0 else u a * u b
    with hM₀def
  have hM₀ : IsSymZD M₀ := by
    refine ⟨?_, fun i => by simp [hM₀def]⟩
    ext a b
    simp only [hM₀def, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), mul_comm]
  have key : ∀ y, 2 * bitCast (dot u y) = 2 * ((phiSM s₀ M₀ y).val : ZMod 8) := by
    intro y
    rw [two_dot_eq, phi2_phiSM, zero_add]
    congr 2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp only [hM₀def, Matrix.of_apply, if_neg (ne_of_lt h)]
    · rfl
  unfold DiagDCP
  simp only [key]
  rw [diag_eq_dsm s₀ M₀ hM₀]
  exact isDCP_Dsm _ _

lemma diagDCP_cliff {n : ℕ} (C : Bits n → ZMod 8) (hC : IsCliffordPP C) : DiagDCP C := by
  obtain ⟨d₀, b, hb⟩ := ((theorem_A_3 C).2).mp hC
  have e : C = fun y => d₀ + ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
      (((b u).val : ℕ) : ZMod 8) * (2 * bitCast (dot u y)) := by
    funext y
    rw [hb y, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [e]
  exact diagDCP_add (diagDCP_const _) (diagDCP_sum _ _ fun u _ => diagDCP_nsmul _ (diagDCP_parity u))

lemma diagDCP_par2 {n : ℕ} (f : Bits n → ZMod (2 ^ 2)) (hf : IsParityPP 2 f) :
    DiagDCP (fun y => 2 * (((f y).val : ℕ) : ZMod 8)) := by
  obtain ⟨a₀, a, hfa⟩ := hf
  have hterm : ∀ (c : ZMod 4) (p : ZMod 2), phi2 (c * bitCast p) =
      ((c.val : ℕ) : ZMod 8) * (2 * bitCast p) := by decide
  have e : (fun y => 2 * (((f y).val : ℕ) : ZMod 8)) = fun y => phi2 a₀ +
      ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
        (((a u).val : ℕ) : ZMod 8) * (2 * bitCast (dot u y)) := by
    funext y
    have h1 : (2 : ZMod 8) * (((f y).val : ℕ) : ZMod 8) = phi2 (f y) := rfl
    rw [h1, hfa y, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact hterm (a u) (dot u y)
  rw [e]
  exact diagDCP_add (diagDCP_const _) (diagDCP_sum _ _ fun u _ => diagDCP_nsmul _ (diagDCP_parity u))

lemma isDCP_Zs {n : ℕ} (w : Bits n) : IsDCP (Zs w) := by
  have e : Zs w = Matrix.diagonal (fun y => w8 (((2 : ℕ) : ZMod 8) * (2 * bitCast (dot w y)))) := by
    unfold Zs
    congr 1
    funext y
    rw [← w8_four_bitCast]
    congr 1
    push_cast
    ring
  rw [e]
  exact diagDCP_nsmul 2 (diagDCP_parity w)

/-! ### Bit flips -/

lemma Xs_add {n : ℕ} (a b : Bits n) : Xs (a + b) = Xs a * Xs b := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Xs_apply]
  rw [Finset.sum_eq_single (z + b)]
  · by_cases h : y = z + (a + b)
    · rw [if_pos h, if_pos (by rw [h]; abel), if_pos rfl, mul_one]
    · rw [if_neg h, if_neg (fun h' => h (by rw [h']; abel)), zero_mul]
  · intro w _ hw
    rw [if_neg hw, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma isDCP_Xq {n : ℕ} (i : Fin n) : IsDCP (Xq i) := by
  have h : Xq i * Xq i = 1 := by
    unfold Xq
    rw [← Xs_add, add_self_bits, Xs_zero]
  exact isDCP_of_gen _ (Or.inr (Or.inl ⟨i, rfl⟩)) ⟨⟨Xq i, Xq i, h, h⟩, rfl⟩

lemma isDCP_Xs {n : ℕ} (v : Bits n) : IsDCP (Xs v) := by
  classical
  have hv : v = ∑ i, v i • eb i := by
    funext j
    simp [eb, Finset.sum_apply, Pi.single_apply]
  have key : ∀ s : Finset (Fin n), IsDCP (Xs (∑ i ∈ s, v i • eb i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [Xs_zero] using isDCP_one
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Xs_add]
        refine isDCP_mul ?_ ih
        rcases zmod2_cases (v a) with h | h
        · rw [h, zero_smul, Xs_zero]
          exact isDCP_one
        · rw [h, one_smul]
          exact isDCP_Xq a
  rw [hv]
  exact key _

/-! ### Third-order phase polynomials in parity form -/

/-- The parity form (A.2) of a third-order phase polynomial, valued in `ℤ₈`. -/
def P3 {r : ℕ} (f : Bits r → ZMod 8) : Prop :=
  ∃ (a₀ : ZMod 8) (a : Bits r → ZMod 8), ∀ t, f t = a₀ +
    ∑ u ∈ Finset.univ.filter (fun u : Bits r => u ≠ 0), a u * bitCast (dot u t)

lemma P3_third {r : ℕ} (f : Bits r → ZMod 8) (hf : P3 f) : IsThirdOrderPP f :=
  ((theorem_A_1 (n := r) 3 (by norm_num)).2.2 f).mp
    (((theorem_A_1 (n := r) 3 (by norm_num)).1 f).mpr hf)

lemma P3_zero {r : ℕ} (c : ZMod 8) : P3 (fun _ : Bits r => c) := ⟨c, 0, fun t => by simp⟩

lemma P3_add {r : ℕ} {f g : Bits r → ZMod 8} (hf : P3 f) (hg : P3 g) : P3 (fun t => f t + g t) := by
  obtain ⟨a₀, a, ha⟩ := hf
  obtain ⟨b₀, b, hb⟩ := hg
  refine ⟨a₀ + b₀, a + b, fun t => ?_⟩
  show f t + g t = _
  rw [ha t, hb t]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma P3_smul {r : ℕ} (c : ZMod 8) {f : Bits r → ZMod 8} (hf : P3 f) : P3 (fun t => c * f t) := by
  obtain ⟨a₀, a, ha⟩ := hf
  refine ⟨c * a₀, fun u => c * a u, fun t => ?_⟩
  show c * f t = _
  rw [ha t, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma P3_sum {r : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Bits r → ZMod 8)
    (hF : ∀ i ∈ s, P3 (F i)) : P3 (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P3_zero (r := r) 0
  | insert a s ha ih =>
      have h1 := P3_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

lemma P3_parity {r : ℕ} (w : Bits r) : P3 (fun t => bitCast (dot w t)) := by
  by_cases hw : w = 0
  · subst hw
    have : (fun t : Bits r => (bitCast (dot 0 t) : ZMod 8)) = fun _ => 0 := by
      funext t
      simp [dot, bitCast]
    rw [this]
    exact P3_zero 0
  · refine ⟨0, Pi.single w 1, fun t => ?_⟩
    rw [Finset.sum_eq_single w]
    · rw [Pi.single_eq_same, one_mul, zero_add]
    · intro u _ hu
      rw [Pi.single_eq_of_ne hu, zero_mul]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hw⟩

lemma P3_affine {r : ℕ} (c₀ : ZMod 2) (w : Bits r) : P3 (fun t => bitCast (c₀ + dot w t)) := by
  have e : (fun t : Bits r => (bitCast (c₀ + dot w t) : ZMod 8)) =
      fun t => bitCast c₀ + (1 - 2 * bitCast c₀) * bitCast (dot w t) := by
    funext t
    generalize dot w t = p
    revert c₀ p
    decide
  rw [e]
  exact P3_add (P3_zero _) (P3_smul _ (P3_parity w))

lemma dot_mulVec_add {n r : ℕ} (u : Bits n) (A : Matrix (Fin n) (Fin r) (ZMod 2)) (t : Bits r)
    (b : Bits n) : dot u (A.mulVec t + b) = dot u b + dot (A.transpose.mulVec u) t := by
  rw [dot_add, add_comm]
  congr 1
  show dotProduct u (A.mulVec t) = dotProduct (A.transpose.mulVec u) t
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- A bit times a Clifford phase polynomial of an affine function is a third-order phase
polynomial. -/
lemma cliff_bit_P3 {n r : ℕ} (C : Bits n → ZMod 8) (hC : IsCliffordPP C)
    (A : Matrix (Fin n) (Fin r) (ZMod 2)) (b : Bits n) (k : Fin r) :
    P3 (fun t => bitCast (t k) * C (A.mulVec t + b)) := by
  obtain ⟨d₀, β, hβ⟩ := ((theorem_A_3 C).2).mp hC
  have hid : ∀ s p : ZMod 2, (bitCast s : ZMod 8) * (2 * bitCast p) =
      bitCast s + bitCast p - bitCast (s + p) := by decide
  have e : (fun t => bitCast (t k) * C (A.mulVec t + b)) = fun t =>
      d₀ * bitCast (0 + dot (eb k) t) + ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
        (((β u).val : ℕ) : ZMod 8) * (bitCast (0 + dot (eb k) t) +
          bitCast (dot u b + dot (A.transpose.mulVec u) t) +
          (-1) * bitCast (dot u b + dot (eb k + A.transpose.mulVec u) t)) := by
    funext t
    rw [hβ, zero_add, dot_eb, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [dot_mulVec_add, dot_add_left, dot_eb]
      have := hid (t k) (dot u b + dot (A.transpose.mulVec u) t)
      rw [show t k + (dot u b + dot (A.transpose.mulVec u) t) =
        dot u b + (t k + dot (A.transpose.mulVec u) t) by ring] at this
      linear_combination (((β u).val : ℕ) : ZMod 8) * this
  rw [e]
  refine P3_add (P3_smul _ (P3_affine 0 (eb k))) (P3_sum _ _ fun u _ => P3_smul _ ?_)
  exact P3_add (P3_add (P3_affine 0 (eb k)) (P3_affine _ _)) (P3_smul _ (P3_affine _ _))


lemma neg_one_pow_w8 (t : ZMod 2) : (-1 : ℂ) ^ t.val = w8 (4 * bitCast t) := (w8_four_bitCast t).symm

lemma dual_to_dot {n : ℕ} (f : Module.Dual (ZMod 2) (Bits n)) (v : Bits n) :
    f v = dot (fun i => f (eb i)) v := by
  have hv : v = ∑ i, v i • eb i := by
    funext j
    simp [eb, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma lift_exists {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) :
    ∀ v ∈ XG G, ∃ g ∈ G, piX (g : Mat n) = v := by
  have hdcp : ∀ g ∈ G, IsDCP (g : Mat n) := fun g hg => ⟨g, hG hg, rfl⟩
  have hpi1 : piX ((1 : (Mat n)ˣ) : Mat n) = 0 := by
    have h := piX_mul ((1 : (Mat n)ˣ) : Mat n) ((1 : (Mat n)ˣ) : Mat n) (hdcp 1 G.one_mem)
      (hdcp 1 G.one_mem) (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem G.one_mem G.one_mem))
    rw [← Units.val_mul, mul_one] at h
    have h2 : piX ((1 : (Mat n)ˣ) : Mat n) + piX ((1 : (Mat n)ˣ) : Mat n) =
        piX ((1 : (Mat n)ˣ) : Mat n) + 0 := by
      rw [add_zero]; exact h.symm
    exact (add_left_cancel h2)
  have hpimul : ∀ g ∈ G, ∀ h ∈ G, piX ((g * h : (Mat n)ˣ) : Mat n) =
      piX (g : Mat n) + piX (h : Mat n) := by
    intro g hg h hh
    rw [Units.val_mul]
    exact piX_mul _ _ (hdcp g hg) (hdcp h hh)
      (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem hg hh))
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact ⟨g, hg, rfl⟩
  | zero => exact ⟨1, G.one_mem, hpi1⟩
  | add x y _ _ hx hy =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨h, hh, rfl⟩ := hy
      exact ⟨g * h, G.mul_mem hg hh, hpimul g hg h hh⟩
  | smul a x _ hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rcases zmod2_cases a with rfl | rfl
      · exact ⟨1, G.one_mem, by rw [zero_smul]; exact hpi1⟩
      · exact ⟨g, hg, by rw [one_smul]⟩


/-! ### Clifford phase polynomials under affine maps -/

lemma cliff_comp_affine {n r : ℕ} (C : Bits n → ZMod 8) (hC : IsCliffordPP C)
    (A : Matrix (Fin n) (Fin r) (ZMod 2)) (b : Bits n) :
    IsCliffordPP (fun t => C (A.mulVec t + b)) := by
  obtain ⟨d₀, β, hβ⟩ := ((theorem_A_3 C).2).mp hC
  have e : (fun t => C (A.mulVec t + b)) = fun t => d₀ +
      ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
        (((β u).val : ℕ) : ZMod 8) * (2 * bitCast (dot u b + dot (A.transpose.mulVec u) t)) := by
    funext t
    rw [hβ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dot_mulVec_add]
    ring
  rw [e]
  refine cliff_add _ _ (cliff_zero _) (cliff_sum _ _ fun u _ => cliff_smul _ _ ?_)
  exact cliff_two_affine _ ⟨dot u b, A.transpose.mulVec u, fun _ => rfl⟩

lemma cliff_shift {n : ℕ} (C : Bits n → ZMod 8) (hC : IsCliffordPP C) (z : Bits n) :
    IsCliffordPP (fun y => C (y + z)) := by
  have h := cliff_comp_affine C hC (1 : Matrix (Fin n) (Fin n) (ZMod 2)) z
  simpa [Matrix.one_mulVec] using h

lemma cliff_add' {n : ℕ} {f g : Bits n → ZMod 8} (hf : IsCliffordPP f) (hg : IsCliffordPP g) :
    IsCliffordPP (fun x => f x + g x) := cliff_add f g hf hg

lemma cliff_neg {n : ℕ} {f : Bits n → ZMod 8} (hf : IsCliffordPP f) :
    IsCliffordPP (fun x => -f x) := by
  have h7 : ((7 : ℕ) : ZMod 8) = -1 := by decide
  have e : (fun x => -f x) = fun x => ((7 : ℕ) : ZMod 8) * f x := by
    funext x
    rw [h7]
    ring
  rw [e]
  exact cliff_smul 7 f hf

lemma cliff_sub' {n : ℕ} {f g : Bits n → ZMod 8} (hf : IsCliffordPP f) (hg : IsCliffordPP g) :
    IsCliffordPP (fun x => f x - g x) := by
  have := cliff_add' hf (cliff_neg hg)
  simpa [sub_eq_add_neg] using this

/-- The phase correction used after an `X(m)` measurement: `d + [ℓ](Δ_m d + 4β)` is Clifford. -/
lemma cliff_bit_deriv {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d) (m : Bits n)
    (c : ZMod 2) (u : Bits n) (β : ZMod 2) :
    IsCliffordPP (fun y => d y + bitCast (c + dot u y) * (d (y + m) - d y + 4 * bitCast β)) := by
  obtain ⟨r, ℓ, ⟨w, hw⟩, hder⟩ := theorem_A_4 d hd m
  have e : (fun y => d y + bitCast (c + dot u y) * (d (y + m) - d y + 4 * bitCast β)) =
      fun y => d y + ((r.val : ℕ) : ZMod 8) * (2 * bitCast (c + dot u y)) +
        ((2 * bitCast (c + dot u y) + 2 * bitCast (β + dot w y)) +
          ((7 : ℕ) : ZMod 8) * (2 * bitCast ((c + β) + dot (u + w) y))) := by
    funext y
    have h1 := hder y
    unfold dderiv at h1
    rw [h1, hw y, dot_add_left]
    have key : ∀ a b e : ZMod 2, (bitCast a : ZMod 8) * (4 * bitCast b + 4 * bitCast e) =
        (2 * bitCast a + 2 * bitCast (e + b)) + ((7 : ℕ) : ZMod 8) *
          (2 * bitCast ((a + e) + b)) := by decide
    have := key (c + dot u y) (dot w y) β
    rw [show c + β + (dot u y + dot w y) = (c + dot u y + β) + dot w y by ring]
    linear_combination this
  rw [e]
  refine cliff_add' (cliff_add' hd (cliff_smul _ _ (cliff_two_affine _ ⟨c, u, fun _ => rfl⟩))) ?_
  refine cliff_add' (cliff_add' (cliff_two_affine _ ⟨c, u, fun _ => rfl⟩)
    (cliff_two_affine _ ⟨β, w, fun _ => rfl⟩)) (cliff_smul _ _ (cliff_two_affine _ ⟨_, _, fun _ => rfl⟩))

/-! ### DCP operators as `diag(ω₈^d) X(x)` -/

lemma dcp_nf {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (d : Bits n → ZMod 8) (x : Bits n), IsCliffordPP d ∧
      ∀ (φ : Bits n → ℂ) (y : Bits n), U.mulVec φ y = w8 (d y) * φ (y + x) := by
  obtain ⟨k, s, M, hM, hU'⟩ := piX_spec U hU
  refine ⟨fun y => k + 2 * ((phiSM s M y).val : ZMod 8), piX U,
    cliff_add' (cliff_zero k) (cliff_phiSM s M), fun φ y => ?_⟩
  have h1 : U.mulVec φ y = (nfOp k s M (piX U)).mulVec φ y := by rw [← hU']
  rw [h1, nfOp_mulVec k s M hM, I_pow_eq_w8, ← mul_assoc, ← w8_add]

lemma diagX_mulVec {n : ℕ} (d : Bits n → ZMod 8) (x : Bits n) (φ : Bits n → ℂ) (y : Bits n) :
    (Matrix.diagonal (fun y => w8 (d y)) * Xs x).mulVec φ y = w8 (d y) * φ (y + x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Xs_mulVec]

lemma isDCP_diagX {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d) (x : Bits n) :
    IsDCP (Matrix.diagonal (fun y => w8 (d y)) * Xs x) :=
  isDCP_mul (diagDCP_cliff d hd) (isDCP_Xs x)


/-! ### Scaled phase-polynomial vectors -/

open Classical in
/-- `φ = K ∑_{y ∈ S} ω₈^{q(y)} |y⟩` with `K ≠ 0`. -/
def SPP {n : ℕ} (φ : Bits n → ℂ) (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) :
    Prop :=
  (S : Set (Bits n)).Nonempty ∧ IsThirdOrderPP q ∧
    ∃ K : ℂ, K ≠ 0 ∧ ∀ y, φ y = if y ∈ S then K * w8 (q y) else 0

open Classical in
lemma SPP_apply_mem {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} {K : ℂ} (hK : ∀ y, φ y = if y ∈ S then K * w8 (q y) else 0)
    {y : Bits n} (hy : y ∈ S) : φ y = K * w8 (q y) := by
  rw [hK y, if_pos hy]

open Classical in
lemma SPP_apply_nmem {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} {K : ℂ} (hK : ∀ y, φ y = if y ∈ S then K * w8 (q y) else 0)
    {y : Bits n} (hy : y ∉ S) : φ y = 0 := by
  rw [hK y, if_neg hy]

lemma SPP_supp {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (y : Bits n) : φ y ≠ 0 ↔ y ∈ S := by
  obtain ⟨_, _, K, hK0, hK⟩ := h
  constructor
  · intro hy
    by_contra hS
    exact hy (SPP_apply_nmem hK hS)
  · intro hy
    rw [SPP_apply_mem hK hy]
    exact mul_ne_zero hK0 (w8_ne_zero _)

lemma SPP_ne_zero {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) : φ ≠ 0 := by
  obtain ⟨y, hy⟩ := h.1
  intro h0
  have := (SPP_supp h y).mpr hy
  rw [h0, Pi.zero_apply] at this
  exact this rfl

lemma vnorm_pos {n : ℕ} {φ : Bits n → ℂ} (h : φ ≠ 0) : 0 < vnorm φ := by
  unfold vnorm
  apply Real.sqrt_pos.mpr
  obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  have h1 : 0 < ‖φ y‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun x => ‖φ x‖ ^ 2)
    (fun x _ => by positivity) (Finset.mem_univ y))

lemma normalize_smul_unit {n : ℕ} (c : ℂ) (hc : c ≠ 0) (v : Bits n → ℂ) (hv : vnorm v = 1) :
    DCPSim.normalize (c • v) = Complex.exp (Complex.arg c * Complex.I) • v := by
  rw [DCPSim.normalize, vnorm_smul, hv, mul_one, smul_smul]
  congr 1
  have h := Complex.norm_mul_exp_arg_mul_I c
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hc).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hn]
  exact h.symm

lemma SPP_norm3 {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) : Is3PP (DCPSim.normalize φ) := by
  obtain ⟨hne, hq, K, hK0, hK⟩ := h
  have hN : 0 < Real.sqrt ((S : Set (Bits n)).ncard : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne))
  have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : φ = (K * (Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℂ)) •
      ppVec (S : Set (Bits n)) q := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ppVec]
    by_cases hy : y ∈ S
    · rw [SPP_apply_mem hK hy, Set.indicator_of_mem (show y ∈ (S : Set (Bits n)) from hy)]
      field_simp
    · rw [SPP_apply_nmem hK hy, Set.indicator_of_notMem (show y ∉ (S : Set (Bits n)) from hy),
        mul_zero]
  rw [e, normalize_smul_unit _ (mul_ne_zero hK0 hs) _ (vnorm_ppVec _ hne q)]
  exact ⟨S, q, hne, hq, _, rfl⟩

lemma SPP_of_norm3 {n : ℕ} {φ : Bits n → ℂ} (h0 : φ ≠ 0) (h : Is3PP (DCPSim.normalize φ)) :
    ∃ S q, SPP φ S q := by
  classical
  obtain ⟨S, q, hne, hq, θ, hθ⟩ := h
  have hv := vnorm_pos h0
  have e : φ = ((vnorm φ : ℝ) : ℂ) • DCPSim.normalize φ := by
    rw [DCPSim.normalize, smul_smul]
    have : ((vnorm φ : ℝ) : ℂ) * ((vnorm φ : ℝ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast hv.ne')
    rw [this, one_smul]
  refine ⟨S, q, hne, hq, (vnorm φ : ℂ) * Complex.exp (θ * Complex.I) *
    ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ), ?_, fun y => ?_⟩
  · have hN : 0 < Real.sqrt ((S : Set (Bits n)).ncard : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne))
    have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hN.ne'
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hv.ne') (Complex.exp_ne_zero _))
      (inv_ne_zero hs)
  · conv_lhs => rw [e, hθ]
    rw [Pi.smul_apply, smul_eq_mul, pp_apply]
    by_cases hy : y ∈ S
    · rw [if_pos (show y ∈ (S : Set (Bits n)) from hy), if_pos hy]
      ring
    · rw [if_neg (show y ∉ (S : Set (Bits n)) from hy), if_neg hy, mul_zero]

lemma SPP_smul {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (c : ℂ) (hc : c ≠ 0) : SPP (c • φ) S q := by
  obtain ⟨hne, hq, K, hK0, hK⟩ := h
  refine ⟨hne, hq, c * K, mul_ne_zero hc hK0, fun y => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hK y]
  split_ifs <;> ring

/-- A DCP operator maps a scaled phase-polynomial vector to another one. -/
lemma SPP_dcp {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (U : Mat n) (hU : IsDCP U) :
    ∃ S' q', SPP (U.mulVec φ) S' q' := by
  classical
  obtain ⟨d, x, hd, hUapp⟩ := dcp_nf U hU
  obtain ⟨⟨x₀, hx₀⟩, hq, K, hK0, hK⟩ := h
  set S' : AffineSubspace (ZMod 2) (Bits n) :=
    S.comap (AffineEquiv.constVAdd (ZMod 2) (Bits n) x).toAffineMap with hS'
  have hmem : ∀ y, y ∈ S' ↔ y + x ∈ S := by
    intro y
    rw [hS', AffineSubspace.mem_comap]
    simp [add_comm]
  refine ⟨S', fun y => d y + q (y + x), ⟨x₀ + x, (hmem _).mpr ?_⟩,
    third_add _ _ (third_of_cliff d hd) (third_shift q hq x), K, hK0, fun y => ?_⟩
  · rw [add_assoc, add_self_bits, add_zero]
    exact hx₀
  · rw [hUapp, hK]
    by_cases hy : y + x ∈ S
    · rw [if_pos hy, if_pos ((hmem y).mpr hy), w8_add]
      ring
    · rw [if_neg hy, if_neg (fun h => hy ((hmem y).mp h)), mul_zero]

/-! ### Runs of a circuit -/

lemma runState_zero {n : ℕ} (P : Finset (Fin n)) (ops : List (CircOp n)) (F : ℕ → Mat n)
    (rec : ℕ → ZMod 2) : runState P ops F rec 0 = (F 0).mulVec (plusZeroState P) := rfl

lemma runState_succ_some {n : ℕ} (P : Finset (Fin n)) (ops : List (CircOp n)) (F : ℕ → Mat n)
    (rec : ℕ → ZMod 2) (t : ℕ) (op : CircOp n) (h : ops[t]? = some op) :
    runState P ops F rec (t + 1) = (F (t + 1)).mulVec
      (stepOp op ((List.range (measCount ops t)).map rec) (rec (measCount ops t))
        (runState P ops F rec t)) := by
  simp only [runState, h]

lemma runState_succ_none {n : ℕ} (P : Finset (Fin n)) (ops : List (CircOp n)) (F : ℕ → Mat n)
    (rec : ℕ → ZMod 2) (t : ℕ) (h : ops[t]? = none) :
    runState P ops F rec (t + 1) = (F (t + 1)).mulVec (runState P ops F rec t) := by
  simp only [runState, h]

lemma measCount_succ_some {n : ℕ} (ops : List (CircOp n)) (t : ℕ) (op : CircOp n)
    (h : ops[t]? = some op) :
    measCount ops (t + 1) = measCount ops t + (if op.isMeas then 1 else 0) := by
  unfold measCount
  rw [List.take_add_one, h, List.filter_append, List.length_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

lemma measCount_succ_none {n : ℕ} (ops : List (CircOp n)) (t : ℕ) (h : ops[t]? = none) :
    measCount ops (t + 1) = measCount ops t := by
  unfold measCount
  rw [List.take_add_one, h]
  simp

lemma measCount_mono {n : ℕ} (ops : List (CircOp n)) (t : ℕ) :
    measCount ops t ≤ measCount ops (t + 1) := by
  cases h : ops[t]? with
  | none => rw [measCount_succ_none ops t h]
  | some op => rw [measCount_succ_some ops t op h]; omega

lemma runState_congr {n : ℕ} (P : Finset (Fin n)) (ops : List (CircOp n)) (F : ℕ → Mat n) :
    ∀ (t : ℕ) (rec rec' : ℕ → ZMod 2), (∀ i < measCount ops t, rec i = rec' i) →
      runState P ops F rec t = runState P ops F rec' t := by
  intro t
  induction t with
  | zero => intro rec rec' _; rfl
  | succ t ih =>
      intro rec rec' hrec
      have hmono := measCount_mono ops t
      have ih' := ih rec rec' (fun i hi => hrec i (by omega))
      cases h : ops[t]? with
      | none =>
          rw [runState_succ_none P ops F rec t h, runState_succ_none P ops F rec' t h, ih']
      | some op =>
          rw [runState_succ_some P ops F rec t op h, runState_succ_some P ops F rec' t op h, ih']
          have hpast : (List.range (measCount ops t)).map rec =
              (List.range (measCount ops t)).map rec' := by
            apply List.map_congr_left
            intro i hi
            exact hrec i (by rw [List.mem_range] at hi; omega)
          rw [hpast]
          have hc := measCount_succ_some ops t op h
          cases op with
          | gate g => rfl
          | corr C => rfl
          | measZ v =>
              have : rec (measCount ops t) = rec' (measCount ops t) :=
                hrec _ (by simp [CircOp.isMeas] at hc; omega)
              rw [this]
          | measX m =>
              have : rec (measCount ops t) = rec' (measCount ops t) :=
                hrec _ (by simp [CircOp.isMeas] at hc; omega)
              rw [this]


/-! ### Elementary gates -/

/-- `y ↦ y ⊕ y_c e_t`, the bit permutation of `CNOT_{c→t}`. -/
def cnotLin {n : ℕ} (c t : Fin n) : Bits n →ₗ[ZMod 2] Bits n where
  toFun y := y + Pi.single t (y c)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply]
    by_cases h : i = t
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
      ring
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      ring
  map_smul' a y := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : i = t
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      ring
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      ring

lemma single_ne {n : ℕ} {c t : Fin n} (h : c ≠ t) (a : ZMod 2) : (Pi.single t a : Bits n) c = 0 := by
  simp [Pi.single_apply, h]

lemma cnotLin_apply {n : ℕ} (c t : Fin n) (y : Bits n) : cnotLin c t y = y + Pi.single t (y c) := rfl

lemma cnotLin_invol {n : ℕ} (c t : Fin n) (h : c ≠ t) (y : Bits n) :
    cnotLin c t (cnotLin c t y) = y := by
  rw [cnotLin_apply, cnotLin_apply]
  funext i
  simp only [Pi.add_apply]
  rw [single_ne h, add_zero, add_assoc, zmod2_add_self, add_zero]

lemma cnot_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : Bits n → ℂ) (y : Bits n) :
    (CNOT c t).mulVec ψ y = ψ (cnotLin c t y) := by
  simp only [CNOT, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (cnotLin c t y)]
  · rw [if_pos]
    rw [cnotLin_apply]
    funext i
    simp only [Pi.add_apply]
    rw [single_ne h, add_zero, add_assoc, zmod2_add_self, add_zero]
  · intro x _ hx
    rw [if_neg]
    intro hy
    apply hx
    rw [hy, cnotLin_apply]
    funext i
    simp only [Pi.add_apply]
    rw [single_ne h, add_zero, add_assoc, zmod2_add_self, add_zero]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

lemma Tq_mulVec {n : ℕ} (j : Fin n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Tq j).mulVec ψ y = w8 (bitCast (y j)) * ψ y := by
  rw [Tq, Matrix.mulVec_diagonal]
  congr 1
  rcases zmod2_cases (y j) with h | h
  · rw [h, if_neg (by decide)]
    simp [w8, bitCast]
  · rw [h, if_pos rfl]
    show ω8 = ω8 ^ ((bitCast (1 : ZMod 2) : ZMod 8)).val
    rw [show ((bitCast (1 : ZMod 2) : ZMod 8)).val = 1 by decide, pow_one]

lemma Tdg_mulVec {n : ℕ} (j : Fin n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Tdg j).mulVec ψ y = w8 (7 * bitCast (y j)) * ψ y := by
  rw [Tdg, Matrix.mulVec_diagonal]
  congr 1
  rcases zmod2_cases (y j) with h | h
  · rw [h, if_neg (by decide)]
    simp [w8, bitCast]
  · rw [h, if_pos rfl]
    have : (starRingEnd ℂ) ω8 = (starRingEnd ℂ) (w8 1) := by
      congr 1
      show ω8 = ω8 ^ (1 : ZMod 8).val
      rw [show (1 : ZMod 8).val = 1 from rfl, pow_one]
    rw [this, conj_w8]
    congr 1

lemma isDCP_Yq {n : ℕ} (j : Fin n) : IsDCP (Yq j) := by
  have e : Yq j = w8 2 • (Xq j * Zq j) := by
    rw [Yq]
    congr 1
    rw [show (2 : ZMod 8) = 2 * ((1 : ℕ) : ZMod 8) by norm_num, ← I_pow_eq_w8, pow_one]
  rw [e]
  exact isDCP_w8_smul _ (isDCP_mul (isDCP_Xq j) (isDCP_Zs _))

lemma third_bit {n : ℕ} (j : Fin n) (c : ZMod 8) : IsThirdOrderPP (fun y : Bits n => c * bitCast (y j)) := by
  have h := P3_smul c (P3_parity (eb j))
  apply P3_third
  simpa [dot_eb] using h

/-! ### Scaled phase-polynomial vectors under gates and `Z` measurements -/

lemma SPP_diag {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (τ : Bits n → ZMod 8) (hτ : IsThirdOrderPP τ) :
    SPP (fun y => w8 (τ y) * φ y) S (fun y => q y + τ y) := by
  obtain ⟨hne, hq, K, hK0, hK⟩ := h
  refine ⟨hne, third_add _ _ hq hτ, K, hK0, fun y => ?_⟩
  show w8 (τ y) * φ y = _
  rw [hK y]
  split_ifs
  · rw [w8_add]; ring
  · ring

lemma SPP_lin {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (L : Bits n →ₗ[ZMod 2] Bits n)
    (hL : ∀ y, L (L y) = y) :
    SPP (fun y => φ (L y)) (S.comap L.toAffineMap) (fun y => q (L y)) := by
  classical
  obtain ⟨⟨x₀, hx₀⟩, hq, K, hK0, hK⟩ := h
  have hmem : ∀ y, y ∈ S.comap L.toAffineMap ↔ L y ∈ S := fun y => by
    rw [AffineSubspace.mem_comap]; rfl
  refine ⟨⟨L x₀, (hmem _).mpr (by rw [hL]; exact hx₀)⟩, ?_, K, hK0, fun y => ?_⟩
  · have hq3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
    have h1 := corollary_A_1 3 (by norm_num) q hq3 (LinearMap.toMatrix' L) 0
    have h2 := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp h1
    simpa [LinearMap.toMatrix'_mulVec] using h2
  · show φ (L y) = _
    rw [hK (L y)]
    by_cases hy : L y ∈ S
    · rw [if_pos hy, if_pos ((hmem y).mpr hy)]
    · rw [if_neg hy, if_neg (fun h' => hy ((hmem y).mp h'))]

lemma pauliProj_Z_apply {n : ℕ} (v : Bits n) (b : ZMod 2) (φ : Bits n → ℂ) (y : Bits n) :
    (pauliProj (Zs v) b).mulVec φ y = if dot v y = b then φ y else 0 := by
  rw [pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Zs, Matrix.mulVec_diagonal]
  generalize dot v y = a
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 from rfl] <;> ring

open Classical in
lemma SPP_projZ {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (v : Bits n) (b : ZMod 2)
    (hne : (fun y => if dot v y = b then φ y else 0) ≠ 0) :
    SPP (fun y => if dot v y = b then φ y else 0) (S ⊓ levelSet v 0 b) q := by
  obtain ⟨_, hq, K, hK0, hK⟩ := h
  have hmem : ∀ y, y ∈ S ⊓ levelSet v 0 b ↔ y ∈ S ∧ dot v y = b := by
    intro y
    rw [AffineSubspace.mem_inf_iff, mem_levelSet, zero_add]
  refine ⟨?_, hq, K, hK0, fun y => ?_⟩
  · by_contra hc
    apply hne
    funext y
    rw [Pi.zero_apply]
    split_ifs with h1
    · rw [hK y]
      split_ifs with h2
      · exact absurd ⟨y, (hmem y).mpr ⟨h2, h1⟩⟩ hc
      · rfl
    · rfl
  · show (if dot v y = b then φ y else 0) = _
    rw [hK y]
    by_cases h1 : dot v y = b <;> by_cases h2 : y ∈ S
    · rw [if_pos h1, if_pos h2, if_pos ((hmem y).mpr ⟨h2, h1⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h' => h2 ((hmem y).mp h').1)]
    · rw [if_neg h1, if_neg (fun h' => h1 ((hmem y).mp h').2)]
    · rw [if_neg h1, if_neg (fun h' => h1 ((hmem y).mp h').2)]

lemma SPP_gate {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) (g : ElemGate n) :
    ∃ S' q', SPP (g.mat.mulVec φ) S' q' := by
  cases g with
  | X j => exact SPP_dcp h _ (isDCP_Xq j)
  | Y j => exact SPP_dcp h _ (isDCP_Yq j)
  | Z j => exact SPP_dcp h _ (isDCP_Zs _)
  | cnot c t hct =>
      have e : (ElemGate.cnot c t hct).mat.mulVec φ = fun y => φ (cnotLin c t y) := by
        funext y
        exact cnot_mulVec c t hct φ y
      rw [e]
      exact ⟨_, _, SPP_lin h (cnotLin c t) (cnotLin_invol c t hct)⟩
  | T j =>
      have e : (ElemGate.T j).mat.mulVec φ = fun y => w8 (1 * bitCast (y j)) * φ y := by
        funext y
        rw [one_mul]
        exact Tq_mulVec j φ y
      rw [e]
      exact ⟨_, _, SPP_diag h _ (third_bit j 1)⟩
  | Tdag j =>
      have e : (ElemGate.Tdag j).mat.mulVec φ = fun y => w8 (7 * bitCast (y j)) * φ y := by
        funext y
        exact Tdg_mulVec j φ y
      rw [e]
      exact ⟨_, _, SPP_diag h _ (third_bit j 7)⟩


/-! ### The noisy invariant `ϕ = c · diag(ω₈^d) X(x) Π_A ψ` -/

open Classical in
def NInv {n : ℕ} (ϕ ψ : Bits n → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∃ (d : Bits n → ZMod 8) (x : Bits n) (A : AffineSubspace (ZMod 2) (Bits n)) (c : ℂ),
    IsCliffordPP d ∧ (A : Set (Bits n)) ⊆ supp ψ ∧
    ∀ y, ϕ y = c * w8 (d y) * (if y + x ∈ A then ψ (y + x) else 0)

lemma shiftSub_mem {n : ℕ} (A : AffineSubspace (ZMod 2) (Bits n)) (w z : Bits n) :
    z ∈ A.comap (AffineEquiv.constVAdd (ZMod 2) (Bits n) w).toAffineMap ↔ z + w ∈ A := by
  rw [AffineSubspace.mem_comap]
  simp [add_comm]

lemma ne_zero_of_apply {n : ℕ} {ψ : Bits n → ℂ} {y : Bits n} (h : ψ y ≠ 0) : ψ ≠ 0 :=
  fun h0 => h (by rw [h0, Pi.zero_apply])

lemma exists_ne_of_ne_zero {n : ℕ} {ψ : Bits n → ℂ} (h : ψ ≠ 0) : ∃ y, ψ y ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (funext hc)

open Classical in
lemma NInv_dcp_left {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) (U : Mat n) (hU : IsDCP U) :
    NInv (U.mulVec ϕ) ψ := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  obtain ⟨f, z, hf, hUapp⟩ := dcp_nf U hU
  refine ⟨hψ, fun y => f y + d (y + z), z + x, A, c, cliff_add' hf (cliff_shift d hd z), hA,
    fun y => ?_⟩
  rw [hUapp, hϕ, w8_add, ← add_assoc]
  ring

open Classical in
lemma NInv_dcp_both {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) (U U' : Mat n) (hU : IsDCP U)
    (hU' : IsDCP U') : NInv (U.mulVec ϕ) (U'.mulVec ψ) := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  obtain ⟨g, w, hg, hUapp⟩ := dcp_nf U hU
  obtain ⟨g', w', hg', hU'app⟩ := dcp_nf U' hU'
  set A' := A.comap (AffineEquiv.constVAdd (ZMod 2) (Bits n) w').toAffineMap with hA'
  refine ⟨?_, fun y => g y + d (y + w) - g' (y + (w + x + w')), w + x + w', A', c, ?_, ?_,
    fun y => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := exists_ne_of_ne_zero hψ
    apply ne_zero_of_apply (y := y₀ + w')
    rw [hU'app, add_assoc, add_self_bits, add_zero]
    exact mul_ne_zero (w8_ne_zero _) hy₀
  · exact cliff_sub' (cliff_add' hg (cliff_shift d hd w)) (cliff_shift g' hg' _)
  · intro z hz
    rw [SetLike.mem_coe, shiftSub_mem] at hz
    have := hA hz
    show U'.mulVec ψ z ≠ 0
    rw [hU'app]
    exact mul_ne_zero (w8_ne_zero _) this
  · rw [hUapp, hϕ]
    have e1 : y + (w + x + w') + w' = y + w + x := by
      rw [add_assoc y, add_assoc, add_self_bits, add_zero, add_assoc]
    by_cases hy : y + w + x ∈ A
    · rw [if_pos hy, if_pos (by rw [shiftSub_mem, e1]; exact hy), hU'app, e1]
      beta_reduce
      have hw : w8 (g y + d (y + w) - g' (y + (w + x + w'))) * w8 (g' (y + (w + x + w'))) =
          w8 (g y) * w8 (d (y + w)) := by
        rw [← w8_add, ← w8_add]
        ring_nf
      linear_combination (-(c * ψ (y + w + x))) * hw
    · rw [if_neg hy, if_neg (by rw [shiftSub_mem, e1]; exact hy)]
      ring

open Classical in
lemma NInv_diag {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) (τ : Bits n → ZMod 8)
    (hτ : ∀ x, IsCliffordPP (fun y => τ y - τ (y + x))) :
    NInv (fun y => w8 (τ y) * ϕ y) (fun y => w8 (τ y) * ψ y) := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  refine ⟨?_, fun y => d y + (τ y - τ (y + x)), x, A, c, cliff_add' hd (hτ x), ?_, fun y => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := exists_ne_of_ne_zero hψ
    exact ne_zero_of_apply (y := y₀) (mul_ne_zero (w8_ne_zero _) hy₀)
  · intro z hz
    exact mul_ne_zero (w8_ne_zero _) (hA hz)
  · show w8 (τ y) * ϕ y = _
    rw [hϕ]
    split_ifs
    · rw [w8_add, show τ y - τ (y + x) = τ y + -τ (y + x) by ring, w8_add]
      have : w8 (-τ (y + x)) * w8 (τ (y + x)) = 1 := by rw [← w8_add, neg_add_cancel, w8_zero]
      linear_combination -(c * w8 (d y) * w8 (τ y) * ψ (y + x)) * this
    · ring

lemma cliff_T {n : ℕ} (j : Fin n) (c₁ : ℕ) (x : Bits n) :
    IsCliffordPP (fun y => (c₁ : ZMod 8) * bitCast (y j) - (c₁ : ZMod 8) * bitCast ((y + x) j)) := by
  have hid : ∀ a b : ZMod 2, (bitCast a : ZMod 8) - bitCast (a + b) =
      bitCast b * (2 * bitCast a) + 7 * bitCast b := by decide
  have e : (fun y : Bits n => (c₁ : ZMod 8) * bitCast (y j) - (c₁ : ZMod 8) * bitCast ((y + x) j)) =
      fun y => ((((c₁ : ZMod 8) * bitCast (x j)).val : ℕ) : ZMod 8) * (2 * bitCast (0 + dot (eb j) y)) +
        7 * (c₁ : ZMod 8) * bitCast (x j) := by
    funext y
    rw [ZMod.natCast_zmod_val, zero_add, dot_eb, Pi.add_apply, ← mul_sub, hid]
    ring
  rw [e]
  exact cliff_add' (cliff_smul _ _ (cliff_two_affine _ ⟨0, eb j, fun _ => rfl⟩)) (cliff_zero _)

open Classical in
lemma NInv_lin {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) (L : Bits n →ₗ[ZMod 2] Bits n)
    (hL : ∀ y, L (L y) = y) : NInv (fun y => ϕ (L y)) (fun y => ψ (L y)) := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  have hmem : ∀ y, y ∈ A.comap L.toAffineMap ↔ L y ∈ A := fun y => by
    rw [AffineSubspace.mem_comap]; rfl
  have hdL : IsCliffordPP (fun y => d (L y)) := by
    have h1 := cliff_comp_affine d hd (LinearMap.toMatrix' L) 0
    simpa [LinearMap.toMatrix'_mulVec] using h1
  refine ⟨?_, fun y => d (L y), L x, A.comap L.toAffineMap, c, hdL, ?_, fun y => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := exists_ne_of_ne_zero hψ
    apply ne_zero_of_apply (y := L y₀)
    show ψ (L (L y₀)) ≠ 0
    rw [hL]
    exact hy₀
  · intro z hz
    rw [SetLike.mem_coe, hmem] at hz
    exact hA hz
  · show ϕ (L y) = _
    rw [hϕ]
    have e1 : L (y + L x) = L y + x := by rw [map_add, hL]
    by_cases hy : L y + x ∈ A
    · rw [if_pos hy, if_pos (by rw [hmem, e1]; exact hy)]
      show _ = c * w8 (d (L y)) * ψ (L (y + L x))
      rw [e1]
    · rw [if_neg hy, if_neg (by rw [hmem, e1]; exact hy)]

open Classical in
lemma NInv_measZ {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) (v : Bits n) (b : ZMod 2)
    (hne : (pauliProj (Zs v) b).mulVec ϕ ≠ 0) :
    ∃ b'' : ZMod 2, NInv ((pauliProj (Zs v) b).mulVec ϕ) ((pauliProj (Zs v) b'').mulVec ψ) := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  set b'' := b + dot v x with hb''
  have hiff : ∀ y, dot v (y + x) = b'' ↔ dot v y = b := by
    intro y
    rw [dot_add, hb'']
    constructor
    · intro h1; linear_combination h1
    · intro h1; rw [h1]
  refine ⟨b'', ?_, d, x, A ⊓ levelSet v 0 b'', c, hd, ?_, fun y => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := exists_ne_of_ne_zero hne
    rw [pauliProj_Z_apply] at hy₀
    split_ifs at hy₀ with h1
    · rw [hϕ] at hy₀
      split_ifs at hy₀ with h2
      · apply ne_zero_of_apply (y := y₀ + x)
        rw [pauliProj_Z_apply, if_pos ((hiff y₀).mpr h1)]
        intro h0
        rw [h0, mul_zero] at hy₀
        exact hy₀ rfl
      · exact absurd (by rw [mul_zero]) hy₀
    · exact absurd rfl hy₀
  · intro z hz
    rw [SetLike.mem_coe, AffineSubspace.mem_inf_iff, mem_levelSet, zero_add] at hz
    show (pauliProj (Zs v) b'').mulVec ψ z ≠ 0
    rw [pauliProj_Z_apply, if_pos hz.2]
    exact hA hz.1
  · rw [pauliProj_Z_apply, pauliProj_Z_apply, hϕ]
    have hmem : y + x ∈ A ⊓ levelSet v 0 b'' ↔ y + x ∈ A ∧ dot v y = b := by
      rw [AffineSubspace.mem_inf_iff, mem_levelSet, zero_add, hiff]
    by_cases h1 : dot v y = b <;> by_cases h2 : y + x ∈ A
    · rw [if_pos h1, if_pos h2, if_pos (hmem.mpr ⟨h2, h1⟩), if_pos ((hiff y).mpr h1)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h' => h2 (hmem.mp h').1)]
    · rw [if_neg h1, if_neg (fun h' => h1 (hmem.mp h').2), mul_zero]
    · rw [if_neg h1, if_neg (fun h' => h1 (hmem.mp h').2), mul_zero]


/-! ### `X(m)` measurements on the noisy state -/

lemma mem_sup_span {n : ℕ} (D : Submodule (ZMod 2) (Bits n)) (m v : Bits n) :
    v ∈ D ⊔ Submodule.span (ZMod 2) {m} ↔ v ∈ D ∨ v + m ∈ D := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases zmod2_cases a with rfl | rfl
    · left; simpa using hy
    · right
      rw [one_smul, add_assoc, add_self_bits, add_zero]
      exact hy
  · rintro (h | h)
    · exact ⟨v, h, 0, Submodule.zero_mem _, add_zero v⟩
    · refine ⟨v + m, h, m, Submodule.mem_span_singleton_self m, ?_⟩
      rw [add_assoc, add_self_bits, add_zero]

lemma dual_sep {n : ℕ} (D : Submodule (ZMod 2) (Bits n)) (m : Bits n) (hm : m ∉ D) :
    ∃ w : Bits n, (∀ v ∈ D, dot w v = 0) ∧ dot w m = 1 := by
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
  refine ⟨fun i => f (eb i), fun v hv => ?_, ?_⟩
  · rw [← dual_to_dot]
    have : f v ∈ D.map f := Submodule.mem_map_of_mem hv
    rwa [hf2, Submodule.mem_bot] at this
  · rw [← dual_to_dot]
    rcases zmod2_cases (f m) with h | h
    · exact absurd h hf1
    · exact h

open Classical in
lemma SPP_restrict {n : ℕ} {ψ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP ψ S q) (A : AffineSubspace (ZMod 2) (Bits n))
    (hAS : ∀ z ∈ A, z ∈ S) (hAne : (A : Set (Bits n)).Nonempty) :
    SPP (fun y => if y ∈ A then ψ y else 0) A q := by
  obtain ⟨_, hq, K, hK0, hK⟩ := h
  refine ⟨hAne, hq, K, hK0, fun y => ?_⟩
  show (if y ∈ A then ψ y else 0) = _
  by_cases hy : y ∈ A
  · rw [if_pos hy, if_pos hy, hK y, if_pos (hAS y hy)]
  · rw [if_neg hy, if_neg hy]

lemma projX_eigen {n : ℕ} (ψ : Bits n → ℂ) (m : Bits n) (c₀ : ZMod 2)
    (hc₀ : ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z) :
    (pauliProj (Xs m) c₀).mulVec ψ = ψ := by
  funext y
  rw [pauliProj_X_apply, hc₀, ← mul_assoc, ← pow_add]
  have : (-1 : ℂ) ^ (c₀.val + c₀.val) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [this]
  ring

open Classical in
/-- The shift case of an `X(m)` measurement on `c · diag(ω₈^d) X(x) Π_A ψ` with `m ∉ A⃗`. -/
lemma measX_shift_core {n : ℕ} {ϕ ψ ψ' : Bits n → ℂ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d)
    (x : Bits n) (A : AffineSubspace (ZMod 2) (Bits n)) (c : ℂ) (hA : (A : Set (Bits n)) ⊆ supp ψ)
    (hϕ : ∀ y, ϕ y = c * w8 (d y) * (if y + x ∈ A then ψ (y + x) else 0))
    (m : Bits n) (hmA : m ∉ A.direction) (a₀ : Bits n) (ha₀ : a₀ ∈ A) (b β : ZMod 2)
    (c'' κ κ' : ℂ) (hκ0 : κ ≠ 0) (hκ'0 : κ' ≠ 0)
    (hψ'A : ∀ z ∈ A, ψ' z = κ * ψ z) (hψ'Am : ∀ z, z + m ∈ A → ψ' z = κ' * ψ (z + m))
    (hκ : c'' * κ = c / 2) (hκ' : c'' * w8 (4 * bitCast β) * κ' = c / 2 * (-1 : ℂ) ^ b.val) :
    NInv ((pauliProj (Xs m) b).mulVec ϕ) ψ' := by
  obtain ⟨wf, hwf0, hwfm⟩ := dual_sep A.direction m hmA
  have hdirmem : ∀ z, z - a₀ ∈ A.direction ↔ z ∈ A := by
    intro z
    have := AffineSubspace.vsub_right_mem_direction_iff_mem ha₀ z
    rwa [vsub_eq_sub] at this
  set ℓc : ZMod 2 := dot wf x + dot wf a₀ with hℓc
  have hℓA : ∀ y, y + x ∈ A → ℓc + dot wf y = 0 := by
    intro y hy
    have h1 := hwf0 _ ((hdirmem _).mpr hy)
    rw [dot_sub, dot_add] at h1
    rw [hℓc]
    linear_combination h1 + zmod2_add_self (dot wf a₀)
  have hℓAm : ∀ y, y + x + m ∈ A → ℓc + dot wf y = 1 := by
    intro y hy
    have h1 := hwf0 _ ((hdirmem _).mpr hy)
    rw [dot_sub, dot_add, dot_add, hwfm] at h1
    rw [hℓc]
    linear_combination h1 + zmod2_add_self (dot wf a₀) - zmod2_add_self 1
  have hdisj : ∀ z, z ∈ A → z + m ∉ A := by
    intro z hz hzm
    apply hmA
    have := AffineSubspace.vsub_mem_direction hzm hz
    rwa [vsub_eq_sub, add_sub_cancel_left] at this
  set A'' : AffineSubspace (ZMod 2) (Bits n) :=
    AffineSubspace.mk' a₀ (A.direction ⊔ Submodule.span (ZMod 2) {m}) with hA''
  have hmem'' : ∀ z, z ∈ A'' ↔ z ∈ A ∨ z + m ∈ A := by
    intro z
    rw [hA'', AffineSubspace.mem_mk', vsub_eq_sub, mem_sup_span, hdirmem,
      show z - a₀ + m = (z + m) - a₀ by abel, hdirmem]
  set e : Bits n → ZMod 8 := fun y => d y + bitCast (ℓc + dot wf y) * (d (y + m) - d y + 4 * bitCast β)
    with he
  have hecl : IsCliffordPP e := cliff_bit_deriv d hd m ℓc wf β
  have hψ'0 : ψ' ≠ 0 := by
    apply ne_zero_of_apply (y := a₀)
    rw [hψ'A a₀ ha₀]
    exact mul_ne_zero hκ0 (hA ha₀)
  refine ⟨hψ'0, e, x, A'', c'', hecl, ?_, fun y => ?_⟩
  · intro z hz
    rw [SetLike.mem_coe, hmem''] at hz
    show ψ' z ≠ 0
    rcases hz with hz | hz
    · rw [hψ'A z hz]
      exact mul_ne_zero hκ0 (hA hz)
    · rw [hψ'Am z hz]
      exact mul_ne_zero hκ'0 (hA hz)
  · rw [pauliProj_X_apply, hϕ, hϕ, show y + m + x = y + x + m by abel]
    by_cases h1 : y + x ∈ A
    · have h2 : y + x + m ∉ A := hdisj _ h1
      rw [if_pos h1, if_neg h2, if_pos ((hmem'' _).mpr (Or.inl h1)), hψ'A _ h1, he]
      simp only []
      rw [hℓA y h1, show (bitCast (0 : ZMod 2) : ZMod 8) = 0 by decide, zero_mul, add_zero]
      linear_combination -(w8 (d y) * ψ (y + x)) * hκ
    · by_cases h2 : y + x + m ∈ A
      · rw [if_neg h1, if_pos h2, if_pos ((hmem'' _).mpr (Or.inr h2)), hψ'Am _ h2, he]
        simp only []
        rw [hℓAm y h2, show (bitCast (1 : ZMod 2) : ZMod 8) = 1 by decide, one_mul,
          show d y + (d (y + m) - d y + 4 * bitCast β) = d (y + m) + 4 * bitCast β by ring, w8_add]
        linear_combination -(w8 (d (y + m)) * ψ (y + x + m)) * hκ'
      · rw [if_neg h1, if_neg h2, if_neg (fun h => by
          rcases (hmem'' _).mp h with h | h
          · exact h1 h
          · exact h2 h)]
        ring


lemma neg_one_pow_ne_zero (t : ZMod 2) : (-1 : ℂ) ^ t.val ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

lemma neg_one_pow_sq (t : ZMod 2) : (-1 : ℂ) ^ t.val * (-1 : ℂ) ^ t.val = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

open Classical in
lemma NInv_measX {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (hS : SPP ψ S q) (m : Bits n)
    (hcase : m ∉ S.direction ∨ ∃ c₀ : ZMod 2, ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z)
    (b : ZMod 2) (hne : (pauliProj (Xs m) b).mulVec ϕ ≠ 0) :
    ∃ b'' : ZMod 2, NInv ((pauliProj (Xs m) b).mulVec ϕ) ((pauliProj (Xs m) b'').mulVec ψ) := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  have hAS : ∀ z ∈ A, z ∈ S := fun z hz => (SPP_supp hS z).mp (hA hz)
  have hdirAS : A.direction ≤ S.direction := AffineSubspace.direction_le (fun z hz => hAS z hz)
  have hAne : ∃ a₀, a₀ ∈ A := by
    obtain ⟨y₀, hy₀⟩ := exists_ne_of_ne_zero hne
    rw [pauliProj_X_apply, hϕ, hϕ] at hy₀
    by_contra hcon
    push Not at hcon
    rw [if_neg (hcon _), if_neg (hcon _)] at hy₀
    simp at hy₀
  obtain ⟨a₀, ha₀⟩ := hAne
  by_cases hmA : m ∈ A.direction
  · obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ZMod 2, ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z := by
      rcases hcase with h1 | h1
      · exact absurd (hdirAS hmA) h1
      · exact h1
    set ψA : Bits n → ℂ := fun y => if y ∈ A then ψ y else 0 with hψA
    have hSA : SPP ψA A q := SPP_restrict hS A hAS ⟨a₀, ha₀⟩
    have hψA0 : ψA ≠ 0 := SPP_ne_zero hSA
    set lam : ℝ := vnorm ψA with hlam
    have hlam0 : 0 < lam := vnorm_pos hψA0
    have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
    set ψh : Bits n → ℂ := DCPSim.normalize ψA with hψh
    have hψhapp : ∀ z, ψh z = (lam : ℂ)⁻¹ * ψA z := fun z => by
      rw [hψh, DCPSim.normalize, Pi.smul_apply, smul_eq_mul]
    have h3 : Is3PP ψh := SPP_norm3 hSA
    have hmemA : ∀ y, y + m ∈ A ↔ y ∈ A := mem_T_add A m hmA
    have hXA : (Xs m).mulVec ψA = ((-1 : ℂ) ^ c₀.val) • ψA := by
      funext y
      rw [Xs_mulVec, Pi.smul_apply, smul_eq_mul, hψA]
      simp only []
      by_cases hy : y ∈ A
      · rw [if_pos ((hmemA y).mpr hy), if_pos hy, hc₀]
      · rw [if_neg (fun h => hy ((hmemA y).mp h)), if_neg hy, mul_zero]
    have hdetA : (Xs m).mulVec ψh = ((-1 : ℂ) ^ c₀.val) • ψh := by
      rw [hψh, DCPSim.normalize, Matrix.mulVec_smul, hXA, smul_comm]
    set E : Mat n := Matrix.diagonal (fun y => w8 (d y)) * Xs x with hEdef
    have hE : IsDCP E := isDCP_diagX d hd x
    have hϕE : ϕ = (c * lam) • E.mulVec ψh := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, hEdef, diagX_mulVec, hϕ, hψhapp, hψA]
      simp only []
      split_ifs
      · field_simp
      · ring
    have hPi : (pauliProj (Xs m) b).mulVec ϕ =
        (c * lam) • (pauliProj (Xs m) b).mulVec (E.mulVec ψh) := by
      rw [hϕE, Matrix.mulVec_smul]
    have hPine : (pauliProj (Xs m) b).mulVec (E.mulVec ψh) ≠ 0 :=
      fun h0 => hne (by rw [hPi, h0, smul_zero])
    obtain ⟨Es, B, c₁, hEs, hB, hEq⟩ := (theorem_5 ψh h3 m c₀ hdetA).2.2 E hE b hPine
    obtain ⟨g, w, hg, hEsapp⟩ := dcp_nf Es hEs
    have hBA : ∀ z ∈ B, z ∈ A := by
      intro z hz
      have h1 : ψh z ≠ 0 := hB hz
      by_contra hzA
      apply h1
      rw [hψhapp, hψA]
      simp [hzA]
    refine ⟨c₀, ?_, g, w, B, c * c₁, hg, ?_, fun y => ?_⟩
    · rw [projX_eigen ψ m c₀ hc₀]
      exact hψ
    · intro z hz
      show (pauliProj (Xs m) c₀).mulVec ψ z ≠ 0
      rw [projX_eigen ψ m c₀ hc₀]
      exact hA (hBA z hz)
    · rw [projX_eigen ψ m c₀ hc₀, hPi, hEq, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
        hEsapp, projSet, Matrix.mulVec_diagonal]
      by_cases hyB : y + w ∈ B
      · rw [Set.indicator_of_mem (show y + w ∈ (B : Set (Bits n)) from hyB), if_pos hyB,
          Pi.one_apply, one_mul, hψhapp, hψA]
        simp only []
        rw [if_pos (hBA _ hyB)]
        field_simp
      · rw [Set.indicator_of_notMem (show y + w ∉ (B : Set (Bits n)) from hyB), if_neg hyB,
          zero_mul]
        ring
  · rcases hcase with hmS | ⟨c₀, hc₀⟩
    · have hout1 : ∀ z ∈ A, z + m ∉ S := by
        intro z hz hzm
        apply hmS
        have := AffineSubspace.vsub_mem_direction hzm (hAS z hz)
        rwa [vsub_eq_sub, add_sub_cancel_left] at this
      have hout2 : ∀ z, z + m ∈ A → z ∉ S := by
        intro z hz hzS
        apply hmS
        have := AffineSubspace.vsub_mem_direction (hAS _ hz) hzS
        rwa [vsub_eq_sub, add_sub_cancel_left] at this
      have hψS : ∀ z, z ∉ S → ψ z = 0 := by
        intro z hz
        by_contra h0
        exact hz ((SPP_supp hS z).mp h0)
      refine ⟨b, measX_shift_core d hd x A c hA hϕ m hmA a₀ ha₀ b 0 c (1 / 2) ((1 / 2) * (-1 : ℂ) ^ b.val)
        (by norm_num) (mul_ne_zero (by norm_num) (neg_one_pow_ne_zero b)) ?_ ?_ ?_ ?_⟩
      · intro z hz
        rw [pauliProj_X_apply, hψS _ (hout1 z hz)]
        ring
      · intro z hz
        rw [pauliProj_X_apply, hψS _ (hout2 z hz)]
        ring
      · ring
      · rw [w8_four_bitCast]
        simp
        ring
    · refine ⟨c₀, measX_shift_core d hd x A c hA hϕ m hmA a₀ ha₀ b (b + c₀) (c / 2) 1
        ((-1 : ℂ) ^ c₀.val) one_ne_zero (neg_one_pow_ne_zero c₀) ?_ ?_ ?_ ?_⟩
      · intro z _
        rw [projX_eigen ψ m c₀ hc₀, one_mul]
      · intro z _
        rw [projX_eigen ψ m c₀ hc₀]
        have := hc₀ (z + m)
        rw [add_assoc, add_self_bits, add_zero] at this
        exact this
      · ring
      · rw [w8_four_bitCast, neg_one_pow_add]
        have := neg_one_pow_sq c₀
        linear_combination (c / 2) * (-1 : ℂ) ^ b.val * this


/-! ### Global phases -/

lemma IsPPRep_phase {n : ℕ} {χ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : IsPPRep χ S q) (α : ℝ) :
    IsPPRep (Complex.exp (α * Complex.I) • χ) S q := by
  obtain ⟨hne, hq, θ, hθ⟩ := h
  refine ⟨hne, hq, α + θ, ?_⟩
  rw [hθ, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma normalize_phase {n : ℕ} (χ : Bits n → ℂ) (α : ℝ) :
    DCPSim.normalize (Complex.exp (α * Complex.I) • χ) =
      Complex.exp (α * Complex.I) • DCPSim.normalize χ := by
  rw [DCPSim.normalize, DCPSim.normalize, vnorm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
    smul_comm]

lemma measCompat_phase {n : ℕ} {χ : Bits n → ℂ} (m : Bits n) (h : MeasCompatible (Xs m) χ)
    (α : ℝ) : MeasCompatible (Xs m) (Complex.exp (α * Complex.I) • χ) := by
  intro μ hμ
  rw [Matrix.mulVec_smul] at hμ
  have hμ' : (pauliProj (Xs m) μ).mulVec χ ≠ 0 := fun h0 => hμ (by rw [h0, smul_zero])
  obtain ⟨S, q, hrep⟩ := h μ hμ'
  refine ⟨S, q, ?_⟩
  rw [postState, Matrix.mulVec_smul, normalize_phase]
  exact IsPPRep_phase hrep α

lemma xcase_phase {n : ℕ} {χ : Bits n → ℂ} (m : Bits n)
    (h : XCase1 χ m ∨ XCase2a χ m ∨ XCase2b χ m) (α : ℝ) :
    XCase1 (Complex.exp (α * Complex.I) • χ) m ∨ XCase2a (Complex.exp (α * Complex.I) • χ) m ∨
      XCase2b (Complex.exp (α * Complex.I) • χ) m := by
  rcases h with ⟨S, q, hrep, h2⟩ | ⟨S, q, hrep, h2, h3⟩ | ⟨S, q, hrep, h2, h3⟩
  · exact Or.inl ⟨S, q, IsPPRep_phase hrep α, h2⟩
  · exact Or.inr (Or.inl ⟨S, q, IsPPRep_phase hrep α, h2, h3⟩)
  · exact Or.inr (Or.inr ⟨S, q, IsPPRep_phase hrep α, h2, h3⟩)

lemma SPP_rep {n : ℕ} {φ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP φ S q) : IsPPRep (DCPSim.normalize φ) S q := by
  obtain ⟨hne, hq, K, hK0, hK⟩ := h
  have hN : 0 < Real.sqrt ((S : Set (Bits n)).ncard : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne))
  have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : φ = (K * (Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℂ)) •
      ppVec (S : Set (Bits n)) q := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ppVec]
    by_cases hy : y ∈ S
    · rw [SPP_apply_mem hK hy, Set.indicator_of_mem (show y ∈ (S : Set (Bits n)) from hy)]
      field_simp
    · rw [SPP_apply_nmem hK hy, Set.indicator_of_notMem (show y ∉ (S : Set (Bits n)) from hy),
        mul_zero]
  rw [e, normalize_smul_unit _ (mul_ne_zero hK0 hs) _ (vnorm_ppVec _ hne q)]
  exact ⟨hne, hq, _, rfl⟩

lemma vnorm_diagX {n : ℕ} (d : Bits n → ZMod 8) (x : Bits n) (χ : Bits n → ℂ) :
    vnorm ((Matrix.diagonal (fun y => w8 (d y)) * Xs x).mulVec χ) = vnorm χ := by
  unfold vnorm
  congr 1
  simp only [diagX_mulVec, norm_mul, norm_w8, one_mul]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => rfl)

lemma vnorm_normalize {n : ℕ} {χ : Bits n → ℂ} (h : χ ≠ 0) : vnorm (DCPSim.normalize χ) = 1 := by
  rw [DCPSim.normalize, vnorm_smul]
  have hv := vnorm_pos h
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le, inv_mul_cancel₀ hv.ne']

lemma Xs_Zs_anti {n : ℕ} (m z : Bits n) (hzm : dot z m = 1) : Xs m * Zs z = -(Zs z * Xs m) := by
  ext y w
  rw [Zs, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul, Xs_apply]
  by_cases h : y = w + m
  · rw [if_pos h, h, dot_add, hzm, neg_one_pow_add]
    simp [show (1 : ZMod 2).val = 1 from rfl]
  · rw [if_neg h]
    simp

open Classical in
/-- Claim (i) for one noisy state. -/
lemma measX_claim {n : ℕ} {ϕ ψ : Bits n → ℂ} (h : NInv ϕ ψ) {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (hS : SPP ψ S q) (m : Bits n)
    (hcase : m ∉ S.direction ∨ ∃ c₀ : ZMod 2, ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z)
    (hϕ0 : ϕ ≠ 0) :
    MeasCompatible (Xs m) (DCPSim.normalize ϕ) ∧
      (XCase1 (DCPSim.normalize ϕ) m ∨ XCase2a (DCPSim.normalize ϕ) m ∨
        XCase2b (DCPSim.normalize ϕ) m) := by
  obtain ⟨hψ, d, x, A, c, hd, hA, hϕ⟩ := h
  have hAS : ∀ z ∈ A, z ∈ S := fun z hz => (SPP_supp hS z).mp (hA hz)
  have hdirAS : A.direction ≤ S.direction := AffineSubspace.direction_le (fun z hz => hAS z hz)
  obtain ⟨y₀, hy₀⟩ := exists_ne_of_ne_zero hϕ0
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hϕ, h0] at hy₀
    simp at hy₀
  have ha₀ : y₀ + x ∈ A := by
    by_contra hcon
    rw [hϕ, if_neg hcon, mul_zero] at hy₀
    exact hy₀ rfl
  set a₀ := y₀ + x with ha₀def
  by_cases hmA : m ∈ A.direction
  · obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ZMod 2, ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z := by
      rcases hcase with h1 | h1
      · exact absurd (hdirAS hmA) h1
      · exact h1
    set ψA : Bits n → ℂ := fun y => if y ∈ A then ψ y else 0 with hψA
    have hSA : SPP ψA A q := SPP_restrict hS A hAS ⟨a₀, ha₀⟩
    have hψA0 : ψA ≠ 0 := SPP_ne_zero hSA
    set lam : ℝ := vnorm ψA with hlam
    have hlam0 : 0 < lam := vnorm_pos hψA0
    have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
    set ψh : Bits n → ℂ := DCPSim.normalize ψA with hψh
    have hψhapp : ∀ z, ψh z = (lam : ℂ)⁻¹ * ψA z := fun z => by
      rw [hψh, DCPSim.normalize, Pi.smul_apply, smul_eq_mul]
    have h3 : Is3PP ψh := SPP_norm3 hSA
    have hmemA : ∀ y, y + m ∈ A ↔ y ∈ A := mem_T_add A m hmA
    have hXA : (Xs m).mulVec ψA = ((-1 : ℂ) ^ c₀.val) • ψA := by
      funext y
      rw [Xs_mulVec, Pi.smul_apply, smul_eq_mul, hψA]
      simp only []
      by_cases hy : y ∈ A
      · rw [if_pos ((hmemA y).mpr hy), if_pos hy, hc₀]
      · rw [if_neg (fun h => hy ((hmemA y).mp h)), if_neg hy, mul_zero]
    have hdetA : (Xs m).mulVec ψh = ((-1 : ℂ) ^ c₀.val) • ψh := by
      rw [hψh, DCPSim.normalize, Matrix.mulVec_smul, hXA, smul_comm]
    set E : Mat n := Matrix.diagonal (fun y => w8 (d y)) * Xs x with hEdef
    have hE : IsDCP E := isDCP_diagX d hd x
    have hϕE : ϕ = (c * lam) • E.mulVec ψh := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, hEdef, diagX_mulVec, hϕ, hψhapp, hψA]
      simp only []
      split_ifs
      · field_simp
      · ring
    obtain ⟨hcomp, hcases⟩ := (theorem_5 ψh h3 m c₀ hdetA).2.1 E hE
    have hvE : vnorm (E.mulVec ψh) = 1 := by
      rw [hEdef, vnorm_diagX, hψh, vnorm_normalize hψA0]
    have hnorm : DCPSim.normalize ϕ =
        Complex.exp (Complex.arg (c * lam) * Complex.I) • E.mulVec ψh := by
      rw [hϕE, normalize_smul_unit _ (mul_ne_zero hc0 hl) _ hvE]
    rw [hnorm]
    exact ⟨measCompat_phase m hcomp _, xcase_phase m hcases _⟩
  · obtain ⟨_, hq, K, hK0, hK⟩ := hS
    have hdirmem : ∀ z, z - a₀ ∈ A.direction ↔ z ∈ A := by
      intro z
      have := AffineSubspace.vsub_right_mem_direction_iff_mem ha₀ z
      rwa [vsub_eq_sub] at this
    set A' : AffineSubspace (ZMod 2) (Bits n) := AffineSubspace.mk' (a₀ + x) A.direction with hA'
    have hmem' : ∀ y, y ∈ A' ↔ y + x ∈ A := by
      intro y
      rw [hA', AffineSubspace.mem_mk', vsub_eq_sub, ← hdirmem]
      have : y - (a₀ + x) = y + x - a₀ := by
        have hx : -x = x := neg_eq_of_add_eq_zero_left (add_self_bits x)
        rw [sub_add_eq_sub_sub, sub_eq_add_neg (y - a₀) x, hx]
        abel
      rw [this]
    have hSPPϕ : SPP ϕ A' (fun y => d y + q (y + x)) := by
      refine ⟨⟨y₀, (hmem' y₀).mpr ha₀⟩, third_add _ _ (third_of_cliff d hd) (third_shift q hq x),
        c * K, mul_ne_zero hc0 hK0, fun y => ?_⟩
      rw [hϕ]
      by_cases hy : y + x ∈ A
      · rw [if_pos hy, if_pos ((hmem' y).mpr hy), hK, if_pos (hAS _ hy), w8_add]
        ring
      · rw [if_neg hy, if_neg (fun h => hy ((hmem' y).mp h)), mul_zero]
    have hrep := SPP_rep hSPPϕ
    have hmA' : m ∉ A'.direction := by
      rw [hA', AffineSubspace.direction_mk']
      exact hmA
    obtain ⟨wf, hwf0, hwfm⟩ := dual_sep A.direction m hmA
    have h3 : Is3PP (DCPSim.normalize ϕ) := ⟨A', _, hrep⟩
    have hconst : ∀ y, y ∈ A' → dot wf y = dot wf a₀ + dot wf x := by
      intro y hy
      have h1 := hwf0 _ ((hdirmem _).mpr ((hmem' y).mp hy))
      rw [dot_sub, dot_add] at h1
      linear_combination h1 - zmod2_add_self (dot wf x)
    have hstab : (Zs wf).mulVec (DCPSim.normalize ϕ) =
        ((-1 : ℂ) ^ (dot wf a₀ + dot wf x).val) • DCPSim.normalize ϕ := by
      funext y
      rw [Zs, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y ∈ A'
      · rw [hconst y hy]
      · have h0 : DCPSim.normalize ϕ y = 0 := by
          rw [DCPSim.normalize, Pi.smul_apply, smul_eq_mul]
          have : ϕ y = 0 := by
            by_contra h1
            exact hy ((SPP_supp hSPPϕ y).mp h1)
          rw [this, mul_zero]
        rw [h0, mul_zero, mul_zero]
    have hcomp := (theorem_6 (DCPSim.normalize ϕ) h3 wf _ hstab m (Xs_Zs_anti m wf hwfm)).1
    exact ⟨hcomp, Or.inl ⟨A', _, hrep, hmA'⟩⟩


/-! ### Assembling the induction -/

open Classical in
lemma NInv_self {n : ℕ} {ψ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : SPP ψ S q) : NInv ψ ψ := by
  refine ⟨SPP_ne_zero h, fun _ => 0, 0, S, 1, cliff_zero 0, ?_, fun y => ?_⟩
  · intro z hz
    exact (SPP_supp h z).mpr hz
  · rw [add_zero, w8_zero, one_mul, one_mul]
    split_ifs with hy
    · rfl
    · by_contra h1
      exact hy ((SPP_supp h y).mp h1)

lemma stepOp_zero {n : ℕ} (op : CircOp n) (past : List (ZMod 2)) (b : ZMod 2) :
    stepOp op past b 0 = 0 := by
  cases op <;> simp [stepOp, Matrix.mulVec_zero]

lemma IsPPRep_supp {n : ℕ} {χ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (h : IsPPRep χ S q) (y : Bits n) : χ y ≠ 0 ↔ y ∈ S := by
  classical
  obtain ⟨hne, _, θ, hθ⟩ := h
  have hN : 0 < Real.sqrt ((S : Set (Bits n)).ncard : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne))
  have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hθ, pp_apply]
  by_cases hy : y ∈ S
  · rw [if_pos (show y ∈ (S : Set (Bits n)) from hy)]
    exact ⟨fun _ => hy, fun _ => mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hs))
      (w8_ne_zero _)⟩
  · rw [if_neg (show y ∉ (S : Set (Bits n)) from hy)]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hy⟩

lemma normalize_apply_ne {n : ℕ} {ψ : Bits n → ℂ} (h : ψ ≠ 0) (y : Bits n) :
    DCPSim.normalize ψ y ≠ 0 ↔ ψ y ≠ 0 := by
  rw [DCPSim.normalize, Pi.smul_apply, smul_eq_mul]
  have hv : ((vnorm ψ : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (vnorm_pos h).ne')
  exact ⟨fun h1 h2 => h1 (by rw [h2, mul_zero]), fun h1 => mul_ne_zero hv h1⟩

/-- The ideal hypothesis in terms of a phase-polynomial representation. -/
lemma ideal_case {n : ℕ} {ψ : Bits n → ℂ} {S : AffineSubspace (ZMod 2) (Bits n)}
    {q : Bits n → ZMod 8} (hS : SPP ψ S q) (m : Bits n)
    (h : (XCase1 (DCPSim.normalize ψ) m ∧ MeasCompatible (Xs m) (DCPSim.normalize ψ)) ∨
      IsXDeterministic (DCPSim.normalize ψ) m) :
    m ∉ S.direction ∨ ∃ c₀ : ZMod 2, ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z := by
  have hψ0 := SPP_ne_zero hS
  rcases h with ⟨⟨S', q', hrep, hm⟩, _⟩ | hdet
  · left
    have hSS : S = S' := by
      apply SetLike.coe_injective
      ext y
      simp only [SetLike.mem_coe]
      rw [← SPP_supp hS y, ← IsPPRep_supp hrep y, normalize_apply_ne hψ0 y]
    rw [hSS]
    exact hm
  · right
    have hv : ((vnorm ψ : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (vnorm_pos hψ0).ne')
    rcases hdet with h1 | h1
    · refine ⟨0, fun z => ?_⟩
      have := congrFun h1 z
      rw [Xs_mulVec, DCPSim.normalize, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at this
      rw [ZMod.val_zero, pow_zero, one_mul]
      exact mul_left_cancel₀ hv this
    · refine ⟨1, fun z => ?_⟩
      have := congrFun h1 z
      rw [Xs_mulVec, DCPSim.normalize, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul] at this
      rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
      apply mul_left_cancel₀ hv
      rw [this]
      ring

lemma normalize_pos_smul' {n : ℕ} (lam : ℝ) (hlam : 0 < lam) (v : Bits n → ℂ) :
    DCPSim.normalize ((lam : ℂ) • v) = DCPSim.normalize v := by
  rw [DCPSim.normalize, DCPSim.normalize, vnorm_smul, Complex.norm_real,
    Real.norm_of_nonneg hlam.le, smul_smul]
  congr 1
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  push_cast
  by_cases hv : vnorm v = 0
  · rw [hv]; simp
  · have : ((vnorm v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv
    field_simp

/-- The initial product state. -/
def initSub {n : ℕ} (P : Finset (Fin n)) : Submodule (ZMod 2) (Bits n) where
  carrier := {x | ∀ i, i ∉ P → x i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

lemma SPP_init {n : ℕ} (P : Finset (Fin n)) :
    SPP (plusZeroState P) (initSub P).toAffineSubspace (fun _ => 0) := by
  classical
  refine ⟨⟨0, (initSub P).zero_mem⟩, third_const 0, ((Real.sqrt 2)⁻¹ : ℂ) ^ P.card, ?_, fun y => ?_⟩
  · apply pow_ne_zero
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  · rw [plusZeroState, w8_zero, mul_one]
    by_cases hy : y ∈ (initSub P).toAffineSubspace
    · rw [if_pos hy, Set.indicator_of_mem]
      exact hy
    · rw [if_neg hy, Set.indicator_of_notMem]
      exact hy


lemma det_eigen {n : ℕ} {ψ : Bits n → ℂ} (hψ0 : ψ ≠ 0) (m : Bits n)
    (hdet : IsXDeterministic (DCPSim.normalize ψ) m) :
    ∃ c₀ : ZMod 2, ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z := by
  have hv : ((vnorm ψ : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (vnorm_pos hψ0).ne')
  rcases hdet with h1 | h1
  · refine ⟨0, fun z => ?_⟩
    have := congrFun h1 z
    rw [Xs_mulVec, DCPSim.normalize, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at this
    rw [ZMod.val_zero, pow_zero, one_mul]
    exact mul_left_cancel₀ hv this
  · refine ⟨1, fun z => ?_⟩
    have := congrFun h1 z
    rw [Xs_mulVec, DCPSim.normalize, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul] at this
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    apply mul_left_cancel₀ hv
    rw [this]
    ring

lemma projX_eigen' {n : ℕ} (ψ : Bits n → ℂ) (m : Bits n) (c₀ b : ZMod 2)
    (hc₀ : ∀ z, ψ (z + m) = (-1 : ℂ) ^ c₀.val * ψ z) :
    (pauliProj (Xs m) b).mulVec ψ = ((1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ c₀.val)) • ψ := by
  funext y
  rw [pauliProj_X_apply, hc₀, Pi.smul_apply, smul_eq_mul]
  ring

end P2M_thm7

open P2M_thm7


namespace P2M_T1g

open P2M_thm7

open Classical in
lemma ppVec_apply' {n : ℕ} (T : Set (Bits n)) (q : Bits n → ZMod 8) (y : Bits n) :
    ppVec T q y = if y ∈ T then ((Real.sqrt (T.ncard : ℝ))⁻¹ : ℂ) * w8 (q y) else 0 := by
  rw [ppVec]
  by_cases hy : y ∈ T
  · rw [Set.indicator_of_mem hy, if_pos hy]
  · rw [Set.indicator_of_notMem hy, if_neg hy]

lemma ppVec_congr {n : ℕ} (T : Set (Bits n)) (p₁ p₂ : Bits n → ZMod 8) (h : ∀ x ∈ T, p₁ x = p₂ x) :
    ppVec T p₁ = ppVec T p₂ := by
  classical
  funext y
  rw [ppVec_apply', ppVec_apply']
  split_ifs with hy
  · rw [h y hy]
  · rfl

lemma zpp {n : ℕ} (φ : Bits n → ℂ) (z : ℂ) (hz : z ≠ 0) (T : Set (Bits n)) (hT : T.Nonempty)
    (p : Bits n → ZMod 8) (h : φ = z • ppVec T p) :
    vnorm φ ^ 2 = ‖z‖ ^ 2 ∧
      DCPSim.normalize φ = Complex.exp (Complex.arg z * Complex.I) • ppVec T p := by
  subst h
  refine ⟨by rw [vnorm_smul, vnorm_ppVec _ hT, mul_one], normalize_smul_unit z hz _ (vnorm_ppVec _ hT p)⟩

lemma projXa {n : ℕ} (m₀ : Bits n) (μ : ZMod 2) (φ : Bits n → ℂ) (y : Bits n) :
    (pauliProj (Xs m₀) μ).mulVec φ y = (1 / 2 : ℂ) * (φ y + (-1 : ℂ) ^ μ.val * φ (y + m₀)) :=
  pauliProj_X_apply (m₀) μ φ y

lemma sqrt_ncard_ne {n : ℕ} (T : Set (Bits n)) (hT : T.Nonempty) :
    ((Real.sqrt (T.ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
  have hN : (0 : ℝ) < (T.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hT)
  exact_mod_cast (Real.sqrt_pos.mpr hN).ne'

lemma w8_val_exp (k : ZMod 8) :
    w8 k = Complex.exp ((((k.val : ℝ) * (Real.pi / 4)) : ℝ) * Complex.I) := by
  rw [w8, ω8, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sign_w8 (μ : ZMod 2) : (-1 : ℂ) ^ μ.val = w8 (4 * bitCast μ) := (w8_four_bitCast μ).symm

lemma sign_id (μ t : ZMod 2) : (1 : ZMod 8) - 2 * bitCast (μ + t) =
    (1 - 2 * bitCast μ) + -(2 * (-1 : ZMod 8) ^ μ.val * bitCast t) := by
  revert μ t; decide

/-- Case (2b): the post-measurement vector. -/
lemma post_2b {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (g : Bits n → ZMod 2)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = 2 + 4 * bitCast (g x)) (μ : ZMod 2) :
    (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) =
      (((Real.sqrt 2)⁻¹ : ℂ) * w8 (1 - 2 * bitCast μ)) •
        ppVec (S : Set (Bits n)) (fun x => q x - 2 * (-1 : ZMod 8) ^ μ.val * bitCast (g x)) := by
  classical
  funext y
  rw [projXa, Pi.smul_apply, smul_eq_mul, ppVec_apply', ppVec_apply', ppVec_apply']
  by_cases hy : y ∈ S
  · have hym : y + m₀ ∈ S := (mem_T_add S (m₀) hm y).mpr hy
    rw [if_pos (show y ∈ (S : Set (Bits n)) from hy), if_pos (show y + m₀ ∈ (S : Set (Bits n)) from hym),
      if_pos (show y ∈ (S : Set (Bits n)) from hy)]
    have hq : q (y + m₀) = q y + (2 + 4 * bitCast (g y)) := by
      have := hΔ y hy
      unfold dderiv at this
      rw [← this]; ring
    rw [hq, w8_add]
    have hh := half_identity μ (g y)
    rw [sign_id, w8_add (1 - 2 * bitCast μ)] at hh
    rw [show q y - 2 * (-1 : ZMod 8) ^ μ.val * bitCast (g y) =
      q y + -(2 * (-1 : ZMod 8) ^ μ.val * bitCast (g y)) by ring, w8_add (q y)]
    linear_combination ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) * w8 (q y) * hh
  · have hym : y + m₀ ∉ S := fun h => hy ((mem_T_add S (m₀) hm y).mp h)
    rw [if_neg (show y ∉ (S : Set (Bits n)) from hy),
      if_neg (show y + m₀ ∉ (S : Set (Bits n)) from hym), if_neg (show y ∉ (S : Set (Bits n)) from hy)]
    ring

/-- Case (2c): the post-measurement vector. -/
lemma post_2c {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (h : Bits n → ZMod 2) (d : ZMod 8)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = (-1 : ZMod 8) ^ (h x).val * d) (μ : ZMod 2) :
    (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) =
      ((1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * w8 d)) •
        ppVec (S : Set (Bits n)) (fun x => q x + (4 * bitCast μ - d) * bitCast (h x)) := by
  classical
  funext y
  rw [projXa, Pi.smul_apply, smul_eq_mul, ppVec_apply', ppVec_apply', ppVec_apply']
  by_cases hy : y ∈ S
  · have hym : y + m₀ ∈ S := (mem_T_add S (m₀) hm y).mpr hy
    rw [if_pos (show y ∈ (S : Set (Bits n)) from hy), if_pos (show y + m₀ ∈ (S : Set (Bits n)) from hym),
      if_pos (show y ∈ (S : Set (Bits n)) from hy)]
    have hq : q (y + m₀) = q y + (-1 : ZMod 8) ^ (h y).val * d := by
      have := hΔ y hy
      unfold dderiv at this
      rw [← this]; ring
    rw [hq, w8_add, w8_add]
    have key : (1 : ℂ) + (-1 : ℂ) ^ μ.val * w8 ((-1 : ZMod 8) ^ (h y).val * d) =
        (1 + (-1 : ℂ) ^ μ.val * w8 d) * w8 ((4 * bitCast μ - d) * bitCast (h y)) := by
      rcases zmod2_cases (h y) with h0 | h1
      · rw [h0]
        have e0 : ((4 : ZMod 8) * bitCast μ - d) * bitCast (0 : ZMod 2) = 0 := by
          rw [show (bitCast (0 : ZMod 2) : ZMod 8) = 0 by decide, mul_zero]
        rw [e0, w8_zero, show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_mul, mul_one]
      · rw [h1]
        have e1 : ((4 : ZMod 8) * bitCast μ - d) * bitCast (1 : ZMod 2) = 4 * bitCast μ + -d := by
          rw [show (bitCast (1 : ZMod 2) : ZMod 8) = 1 by decide]; ring
        have e2 : (-1 : ZMod 8) ^ (1 : ZMod 2).val * d = -d := by
          rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]; ring
        rw [e1, e2, w8_add, ← sign_w8]
        have hs := neg_one_pow_sq μ
        have hw : w8 d * w8 (-d) = 1 := by rw [← w8_add, add_neg_cancel, w8_zero]
        linear_combination (-1 : ℂ) * hs + (-((-1 : ℂ) ^ μ.val * (-1 : ℂ) ^ μ.val)) * hw
    linear_combination (1 / 2 : ℂ) * ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) *
      w8 (q y) * key
  · have hym : y + m₀ ∉ S := fun h => hy ((mem_T_add S (m₀) hm y).mp h)
    rw [if_neg (show y ∉ (S : Set (Bits n)) from hy),
      if_neg (show y + m₀ ∉ (S : Set (Bits n)) from hym), if_neg (show y ∉ (S : Set (Bits n)) from hy)]
    ring

open Classical in
/-- Case (2a): the projected vector. -/
lemma post_2a {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (f : Bits n → ZMod 2)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = 4 * bitCast (f x)) (μ : ZMod 2) :
    (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) = fun y =>
      if y ∈ S ∧ f y = μ then ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) * w8 (q y) else 0 := by
  classical
  funext y
  rw [projXa, ppVec_apply', ppVec_apply']
  by_cases hy : y ∈ S
  · have hym : y + m₀ ∈ S := (mem_T_add S (m₀) hm y).mpr hy
    rw [if_pos (show y ∈ (S : Set (Bits n)) from hy), if_pos (show y + m₀ ∈ (S : Set (Bits n)) from hym)]
    have hq : q (y + m₀) = q y + 4 * bitCast (f y) := by
      have := hΔ y hy
      unfold dderiv at this
      rw [← this]; ring
    rw [hq, w8_add, w8_four_bitCast]
    by_cases hf : f y = μ
    · rw [if_pos ⟨hy, hf⟩, hf]
      have hs := neg_one_pow_sq μ
      linear_combination (1 / 2 : ℂ) * ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) *
        w8 (q y) * hs
    · rw [if_neg (fun h => hf h.2)]
      have hf' : f y = μ + 1 := by
        rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases (f y) with h | h <;> simp_all <;>
          decide
      rw [hf']
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      rcases zmod2_cases μ with rfl | rfl
      · rw [zero_add, hv0, hv1]; ring
      · rw [show (1 : ZMod 2) + 1 = 0 from rfl, hv0, hv1]; ring
  · have hym : y + m₀ ∉ S := fun h => hy ((mem_T_add S (m₀) hm y).mp h)
    rw [if_neg (show y ∉ (S : Set (Bits n)) from hy),
      if_neg (show y + m₀ ∉ (S : Set (Bits n)) from hym), if_neg (fun h => hy h.1)]
    ring

lemma ncard_trans {n : ℕ} (T : Set (Bits n)) (m : Bits n) :
    ({x | x + m ∈ T} : Set (Bits n)).ncard = T.ncard := by
  have e : ({x | x + m ∈ T} : Set (Bits n)) = (fun x => x + m) '' T := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x + m, hx, by rw [add_assoc, add_self_bits, add_zero]⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [add_assoc, add_self_bits, add_zero]
  rw [e]
  exact Set.ncard_image_of_injective _ (add_left_injective m)

/-- Case (1): the projected vector. -/
lemma post_1 {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8)
    (hq : IsThirdOrderPP q) (m₀ : Bits n) (hm : m₀ ∉ S.direction) (x₀ : Bits n) (hx₀ : x₀ ∈ S)
    (μ : ZMod 2) :
    ∃ q' : Bits n → ZMod 8, IsThirdOrderPP q' ∧
      (∀ x ∈ S, q' x = q x ∧ q' (x + m₀) = q x + 4 * bitCast μ) ∧
      (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) =
        ((Real.sqrt 2)⁻¹ : ℂ) • ppVec {x | x ∈ S ∨ x + m₀ ∈ S} q' := by
  classical
  obtain ⟨w, hw0, hw1⟩ := dual_sep S.direction (m₀) hm
  set m := m₀ with hmdef
  set ℓ : Bits n → ZMod 2 := fun y => dot w x₀ + dot w y with hℓ
  have hℓS : ∀ x ∈ S, ℓ x = 0 := by
    intro x hx
    have h1 := hw0 (x - x₀) (by have := AffineSubspace.vsub_mem_direction hx hx₀; rwa [vsub_eq_sub] at this)
    rw [dot_sub] at h1
    show dot w x₀ + dot w x = 0
    linear_combination h1 + zmod2_add_self (dot w x₀)
  have hℓm : ∀ x ∈ S, ℓ (x + m) = 1 := by
    intro x hx
    show dot w x₀ + dot w (x + m) = 1
    rw [dot_add, hw1]
    have := hℓS x hx
    simp only [hℓ] at this
    linear_combination this
  set q' : Bits n → ZMod 8 := fun y => q (y + ℓ y • m) + 4 * bitCast μ * bitCast (ℓ y) with hq'
  have hq'3 : IsThirdOrderPP q' := by
    have hA : IsThirdOrderPP (fun y => q (y + ℓ y • m)) := by
      have hp3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
      have h1 := corollary_A_1 3 (by norm_num) q hp3 (1 + Matrix.vecMulVec m w) (dot w x₀ • m)
      have h2 := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp h1
      have e : (fun y => q (y + ℓ y • m)) =
          fun y => q ((1 + Matrix.vecMulVec m w).mulVec y + dot w x₀ • m) := by
        funext y
        congr 1
        rw [Matrix.add_mulVec, Matrix.one_mulVec]
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hℓ, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply]
        have : ∑ j, m k * w j * y j = dot w y * m k := by
          unfold dot
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [this]
        ring
      rw [e]
      exact h2
    have hB : IsThirdOrderPP (fun y => 4 * bitCast μ * (bitCast (ℓ y) : ZMod 8)) :=
      P3_third _ (P3_smul (4 * bitCast μ) (P3_affine (dot w x₀) w))
    exact third_add _ _ hA hB
  refine ⟨q', hq'3, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · simp only [hq', hℓS x hx, zero_smul, add_zero]
    rw [show (bitCast (0 : ZMod 2) : ZMod 8) = 0 by decide, mul_zero, add_zero]
  · simp only [hq', hℓm x hx, one_smul]
    rw [add_assoc, add_self_bits, add_zero, show (bitCast (1 : ZMod 2) : ZMod 8) = 1 by decide,
      mul_one]
  · -- cardinality
    have hdisj : Disjoint (S : Set (Bits n)) {x | x + m ∈ S} := by
      rw [Set.disjoint_left]
      intro x hx hxm
      have h1 := AffineSubspace.vsub_mem_direction (show x + m ∈ S from hxm) hx
      rw [vsub_eq_sub, add_sub_cancel_left] at h1
      exact hm h1
    have hT : ({x | x ∈ S ∨ x + m ∈ S} : Set (Bits n)) = (S : Set (Bits n)) ∪ {x | x + m ∈ S} := by
      ext x; simp
    have hcard : ({x | x ∈ S ∨ x + m ∈ S} : Set (Bits n)).ncard = 2 * (S : Set (Bits n)).ncard := by
      have htr := ncard_trans (S : Set (Bits n)) m
      simp only [SetLike.mem_coe] at htr
      rw [hT, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), htr]
      ring
    have hSpos : (0 : ℝ) < ((S : Set (Bits n)).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩)
    have hsq : ((Real.sqrt (({x | x ∈ S ∨ x + m ∈ S} : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) := by
      rw [hcard, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
      push_cast
      ring
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsS : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hSpos).ne'
    funext y
    rw [projXa, Pi.smul_apply, smul_eq_mul, ppVec_apply', ppVec_apply', ppVec_apply', hsq]
    by_cases hy : y ∈ S
    · have hym : y + m ∉ S := fun h => Set.disjoint_left.mp hdisj hy h
      rw [if_pos (show y ∈ (S : Set (Bits n)) from hy), if_neg (show y + m ∉ (S : Set (Bits n)) from hym),
        if_pos (show y ∈ ({x | x ∈ S ∨ x + m ∈ S} : Set (Bits n)) from Or.inl hy)]
      have hq'y : q' y = q y := by
        simp only [hq', hℓS y hy, zero_smul, add_zero]
        rw [show (bitCast (0 : ZMod 2) : ZMod 8) = 0 by decide, mul_zero, add_zero]
      rw [hq'y]
      field_simp
      linear_combination (w8 (q y)) * h2
    · by_cases hym : y + m ∈ S
      · rw [if_neg (show y ∉ (S : Set (Bits n)) from hy), if_pos (show y + m ∈ (S : Set (Bits n)) from hym),
          if_pos (show y ∈ ({x | x ∈ S ∨ x + m ∈ S} : Set (Bits n)) from Or.inr hym)]
        have hq'y : q' y = q (y + m) + 4 * bitCast μ := by
          have := (hℓm (y + m) hym)
          rw [add_assoc, add_self_bits, add_zero] at this
          simp only [hq', this, one_smul]
          rw [show (bitCast (1 : ZMod 2) : ZMod 8) = 1 by decide, mul_one]
        rw [hq'y, w8_add, w8_four_bitCast]
        field_simp
        linear_combination ((-1 : ℂ) ^ μ.val * w8 (q (y + m))) * h2
      · rw [if_neg (show y ∉ (S : Set (Bits n)) from hy), if_neg (show y + m ∉ (S : Set (Bits n)) from hym),
          if_neg (show y ∉ ({x | x ∈ S ∨ x + m ∈ S} : Set (Bits n)) by
            simp only [Set.mem_setOf_eq, not_or]; exact ⟨hy, hym⟩)]
        ring

lemma norm_inv_sqrt2_sq : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma inv_sqrt2_ne : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 := by
  have : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  exact inv_ne_zero this

lemma norm_2c_sq (μ : ZMod 2) (d : ZMod 8) :
    ‖(1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * w8 d)‖ ^ 2 =
      (1 + (-1 : ℝ) ^ μ.val * Real.cos (d.val * Real.pi / 4)) / 2 := by
  rw [w8_val_exp]
  set φ : ℝ := (d.val : ℝ) * (Real.pi / 4) with hφ
  have hφ' : (d.val : ℝ) * Real.pi / 4 = φ := by rw [hφ]; ring
  rw [hφ']
  have hs : (-1 : ℂ) ^ μ.val = (((-1 : ℝ) ^ μ.val : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((-1 : ℝ) ^ μ.val) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hs, Complex.sq_norm, Complex.normSq_apply]
  generalize (-1 : ℝ) ^ μ.val = r at h2 ⊢
  have hre : ((1 / 2 : ℂ) * (1 + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re =
      (1 / 2) * (1 + r * Real.cos φ) := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : ((1 / 2 : ℂ) * (1 + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).im =
      (1 / 2) * (r * Real.sin φ) := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have h1 := Real.sin_sq_add_cos_sq φ
  linear_combination (1 / 4 : ℝ) * r ^ 2 * h1 + (1 / 4 : ℝ) * h2

lemma z2c_ne (μ : ZMod 2) (d : ZMod 8) (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) :
    (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * w8 d) ≠ 0 := by
  intro h
  have h' : 1 + (-1 : ℂ) ^ μ.val * w8 d = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  have hw4 : w8 4 = -1 := by
    have := w8_four_bitCast 1
    rw [show (4 : ZMod 8) * bitCast (1 : ZMod 2) = 4 by decide] at this
    rw [this, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  rcases zmod2_cases μ with rfl | rfl
  · rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_mul] at h'
    have : w8 d = w8 4 := by rw [hw4]; linear_combination h'
    have := w8_inj this
    rcases hd with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
  · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one] at h'
    have : w8 d = w8 0 := by rw [w8_zero]; linear_combination -h'
    have := w8_inj this
    rcases hd with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)

lemma half_card {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (f : Bits n → ZMod 2)
    (hf : IsAffineF2 f) (μ : ZMod 2) (h1 : ∃ x ∈ S, f x = μ) (h2 : ∃ x ∈ S, f x ≠ μ) :
    ({x | x ∈ S ∧ f x = μ} : Set (Bits n)).ncard * 2 = (S : Set (Bits n)).ncard := by
  obtain ⟨c, w, hcw⟩ := hf
  obtain ⟨x₁, hx₁, hf₁⟩ := h1
  obtain ⟨x₂, hx₂, hf₂⟩ := h2
  set v := x₂ - x₁ with hv
  have hvdir : v ∈ S.direction := by
    have := AffineSubspace.vsub_mem_direction hx₂ hx₁
    rwa [vsub_eq_sub] at this
  have hfv : ∀ x, f (x + v) = f x + 1 := by
    intro x
    have hf2' : f x₂ = μ + 1 := by
      rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases (f x₂) with h | h <;> simp_all <;>
        decide
    have hdv : dot w v = 1 := by
      have e1 := hcw x₁
      have e2 := hcw x₂
      rw [hv, dot_sub]
      linear_combination e1 * 0 + hf2' * 0 - e2 + e1 + hf2' - hf₁ + (zmod2_add_self μ) * 0
    rw [hcw, hcw, dot_add, hdv]
    ring
  set A : Set (Bits n) := {x | x ∈ S ∧ f x = μ} with hA
  have hB : ({x | x + v ∈ A} : Set (Bits n)) = {x | x ∈ S ∧ f x ≠ μ} := by
    ext x
    simp only [hA, Set.mem_setOf_eq]
    rw [mem_T_add S v hvdir x, hfv]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun h' => ?_⟩
      rw [h'] at h
      have := zmod2_add_self μ
      rw [add_comm] at h
      have h0 : (1 : ZMod 2) = 0 := by linear_combination h
      exact one_ne_zero h0
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases (f x) with h' | h' <;> simp_all <;>
        decide
  have hcardB := ncard_trans A v
  rw [hB] at hcardB
  have hdisj : Disjoint A {x | x ∈ S ∧ f x ≠ μ} := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h⟩ ⟨_, h'⟩
    exact h' h
  have hunion : A ∪ {x | x ∈ S ∧ f x ≠ μ} = (S : Set (Bits n)) := by
    ext x
    simp only [hA, Set.mem_union, Set.mem_setOf_eq, SetLike.mem_coe]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hfx : f x = μ
      · exact Or.inl ⟨h, hfx⟩
      · exact Or.inr ⟨h, hfx⟩
  have := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hunion, hcardB] at this
  rw [this]
  ring

lemma partB {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty)
    (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (m₀ : Bits n) (hm : m₀ ∉ S.direction)
    (μ : ZMod 2) :
    measProb (Xs m₀) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
      ∃ q' : Bits n → ZMod 8, IsThirdOrderPP q' ∧
        (∀ x ∈ S, q' x = q x ∧ q' (x + m₀) = q x + 4 * bitCast μ) ∧
        ∃ θ : ℝ, postState (Xs m₀) μ (ppVec (S : Set (Bits n)) q) =
          Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∨ x + m₀ ∈ S} q' := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨q', hq', hcond, hpost⟩ := post_1 S q hq m₀ hm x₀ hx₀ μ
  have hT : ({x | x ∈ S ∨ x + m₀ ∈ S} : Set (Bits n)).Nonempty := ⟨x₀, Or.inl hx₀⟩
  obtain ⟨h1, h2⟩ := zpp _ _ inv_sqrt2_ne _ hT q' hpost
  exact ⟨by rw [measProb, h1, norm_inv_sqrt2_sq], q', hq', hcond, _, h2⟩

lemma partC {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (f : Bits n → ZMod 2) (hf : IsAffineF2 f)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = 4 * bitCast (f x)) (μ : ZMod 2) :
    (∀ x ∈ S, f x ≠ μ → True) ∧
    ((∀ x ∈ S, f x ≠ μ) → (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) = 0) ∧
    ((∃ x ∈ S, f x = μ) →
      ∃ z : ℂ, z ≠ 0 ∧ (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) =
        z • ppVec {x | x ∈ S ∧ f x = μ} q ∧
        ‖z‖ ^ 2 = (({x | x ∈ S ∧ f x = μ} : Set (Bits n)).ncard : ℝ) / ((S : Set (Bits n)).ncard : ℝ)) := by
  classical
  have hpost := post_2a S q m₀ hm f hΔ μ
  refine ⟨fun _ _ _ => trivial, fun hTe => ?_, fun ⟨x₁, hx₁, hfx₁⟩ => ?_⟩
  · rw [hpost]
    funext y
    rw [if_neg (fun h => hTe y h.1 h.2)]
    rfl
  · set T : Set (Bits n) := {x | x ∈ S ∧ f x = μ} with hT
    have hTne : T.Nonempty := ⟨x₁, hx₁, hfx₁⟩
    have hSne : (S : Set (Bits n)).Nonempty := ⟨x₁, hx₁⟩
    have hTpos : (0 : ℝ) < (T.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hTne)
    have hSpos : (0 : ℝ) < ((S : Set (Bits n)).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hSne)
    have hsT := Real.sqrt_pos.mpr hTpos
    have hsS := Real.sqrt_pos.mpr hSpos
    refine ⟨((Real.sqrt (T.ncard : ℝ) / Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ), ?_, ?_, ?_⟩
    · exact_mod_cast (div_pos hsT hsS).ne'
    · rw [hpost]
      funext y
      rw [Pi.smul_apply, smul_eq_mul, ppVec_apply']
      by_cases hy : y ∈ S ∧ f y = μ
      · rw [if_pos hy, if_pos (show y ∈ T from hy)]
        have h1 : ((Real.sqrt (T.ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsT.ne'
        have h2 : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsS.ne'
        push_cast
        field_simp
      · rw [if_neg hy, if_neg (show y ∉ T from hy), mul_zero]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_pos hsT hsS).le, div_pow,
        Real.sq_sqrt hTpos.le, Real.sq_sqrt hSpos.le]

open Classical in
lemma probC {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (f : Bits n → ZMod 2) (hf : IsAffineF2 f)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = 4 * bitCast (f x)) (μ : ZMod 2) :
    measProb (Xs m₀) μ (ppVec (S : Set (Bits n)) q) =
        (if ∀ x ∈ S, f x ≠ μ then 0 else if ∀ x ∈ S, f x = μ then 1 else 1 / 2) ∧
      (measProb (Xs m₀) μ (ppVec (S : Set (Bits n)) q) ≠ 0 →
        ∃ θ : ℝ, postState (Xs m₀) μ (ppVec (S : Set (Bits n)) q) =
          Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∧ f x = μ} q) := by
  classical
  obtain ⟨_, hzero, hpos⟩ := partC S q m₀ hm f hf hΔ μ
  by_cases hTe : ∀ x ∈ S, f x ≠ μ
  · have hp : measProb (Xs m₀) μ (ppVec (S : Set (Bits n)) q) = 0 := by
      rw [measProb, hzero hTe]; simp [vnorm]
    rw [if_pos hTe, hp]
    exact ⟨rfl, fun h => absurd rfl h⟩
  · have hex : ∃ x ∈ S, f x = μ := by
      by_contra h
      push Not at h
      exact hTe h
    obtain ⟨x₁, hx₁, hfx₁⟩ := hex
    obtain ⟨z, hz, hφ, hnorm⟩ := hpos ⟨x₁, hx₁, hfx₁⟩
    have hTne : ({x | x ∈ S ∧ f x = μ} : Set (Bits n)).Nonempty := ⟨x₁, hx₁, hfx₁⟩
    obtain ⟨h1, h2⟩ := zpp _ z hz _ hTne q hφ
    refine ⟨?_, fun _ => ⟨_, h2⟩⟩
    rw [measProb, h1, hnorm, if_neg hTe]
    have hSpos : (0 : ℝ) < ((S : Set (Bits n)).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x₁, hx₁⟩)
    by_cases hall : ∀ x ∈ S, f x = μ
    · rw [if_pos hall]
      have hTS : ({x | x ∈ S ∧ f x = μ} : Set (Bits n)) = (S : Set (Bits n)) := by
        ext x
        simp only [Set.mem_setOf_eq, SetLike.mem_coe]
        exact ⟨fun h => h.1, fun h => ⟨h, hall x h⟩⟩
      rw [hTS, div_self hSpos.ne']
    · rw [if_neg hall]
      have hex2 : ∃ x ∈ S, f x ≠ μ := by
        by_contra h
        push Not at h
        exact hall h
      have hc := half_card S f hf μ ⟨x₁, hx₁, hfx₁⟩ hex2
      rw [← hc]
      push_cast
      have hTpos : (0 : ℝ) < (({x | x ∈ S ∧ f x = μ} : Set (Bits n)).ncard : ℝ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hTne)
      field_simp

lemma partD {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty)
    (q : Bits n → ZMod 8) (m₀ : Bits n) (hm : m₀ ∈ S.direction) (g : Bits n → ZMod 2)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = 2 + 4 * bitCast (g x)) (μ : ZMod 2) :
    measProb (Xs m₀) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
      ∃ θ : ℝ, postState (Xs m₀) μ (ppVec (S : Set (Bits n)) q) =
        Complex.exp (θ * Complex.I) •
          ppVec (S : Set (Bits n)) (fun x => q x - 2 * (-1 : ZMod 8) ^ μ.val * bitCast (g x)) := by
  have hpost := post_2b S q m₀ hm g hΔ μ
  have hz : ((Real.sqrt 2)⁻¹ : ℂ) * w8 (1 - 2 * bitCast μ) ≠ 0 :=
    mul_ne_zero inv_sqrt2_ne (by intro h; have := norm_w8 (1 - 2 * bitCast μ); rw [h] at this; simp at this)
  obtain ⟨h1, h2⟩ := zpp _ _ hz _ hS _ hpost
  refine ⟨?_, _, h2⟩
  rw [measProb, h1, norm_mul, mul_pow, norm_w8, one_pow, mul_one, norm_inv_sqrt2_sq]

lemma partE {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty)
    (q : Bits n → ZMod 8) (m₀ : Bits n) (hm : m₀ ∈ S.direction) (h : Bits n → ZMod 2) (d : ZMod 8)
    (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7)
    (hΔ : ∀ x ∈ S, dderiv (m₀) q x = (-1 : ZMod 8) ^ (h x).val * d) (μ : ZMod 2) :
    measProb (Xs m₀) μ (ppVec (S : Set (Bits n)) q) =
        (1 + (-1 : ℝ) ^ μ.val * Real.cos (d.val * Real.pi / 4)) / 2 ∧
      ∃ θ : ℝ, postState (Xs m₀) μ (ppVec (S : Set (Bits n)) q) =
        Complex.exp (θ * Complex.I) •
          ppVec (S : Set (Bits n)) (fun x => q x + (4 * bitCast μ - d) * bitCast (h x)) := by
  have hpost := post_2c S q m₀ hm h d hΔ μ
  obtain ⟨h1, h2⟩ := zpp _ _ (z2c_ne μ d hd) _ hS _ hpost
  exact ⟨by rw [measProb, h1, norm_2c_sq], _, h2⟩

lemma compat_back {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty)
    (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (m₀ : Bits n)
    (h : m₀ ∉ S.direction ∨ (m₀ ∈ S.direction ∧ (Case2aRep S q (m₀) ∨ Case2bRep S q (m₀) ∨
      Case2cRep S q (m₀)))) :
    MeasCompatible (Xs m₀) (ppVec (S : Set (Bits n)) q) := by
  classical
  rcases h with hm | ⟨hm, h2a | h2b | h2c⟩
  · obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨w, hw0, hw1⟩ := dual_sep S.direction (m₀) hm
    have h3 : Is3PP (ppVec (S : Set (Bits n)) q) :=
      ⟨S, q, ⟨x₀, hx₀⟩, hq, 0, by simp⟩
    have hstab : (Zs w).mulVec (ppVec (S : Set (Bits n)) q) =
        ((-1 : ℂ) ^ (dot w x₀).val) • ppVec (S : Set (Bits n)) q := by
      funext y
      rw [Zs, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ppVec_apply']
      by_cases hy : y ∈ (S : Set (Bits n))
      · have hd : dot w y = dot w x₀ := by
          have h1 := hw0 (y - x₀) (by
            have := AffineSubspace.vsub_mem_direction (show y ∈ S from hy) hx₀
            rwa [vsub_eq_sub] at this)
          rw [dot_sub] at h1
          linear_combination h1
        rw [if_pos hy, hd]
      · rw [if_neg hy]
        ring
    exact (theorem_6 _ h3 w (dot w x₀) hstab (m₀) (Xs_Zs_anti (m₀) w hw1)).1
  · intro μ hPi
    obtain ⟨f, hf, hfΔ⟩ := h2a
    obtain ⟨_, hzero, hpos⟩ := partC S q m₀ hm f hf hfΔ μ
    have hex : ∃ x ∈ S, f x = μ := by
      by_contra hc
      push Not at hc
      exact hPi (hzero hc)
    obtain ⟨z, hz, hφ, _⟩ := hpos hex
    obtain ⟨x₁, hx₁, hfx₁⟩ := hex
    obtain ⟨c, w, hcw⟩ := hf
    have hT : ({x | x ∈ S ∧ f x = μ} : Set (Bits n)) =
        ((S ⊓ levelSet w c μ : AffineSubspace (ZMod 2) (Bits n)) : Set (Bits n)) := by
      ext x
      simp only [Set.mem_setOf_eq, SetLike.mem_coe, AffineSubspace.mem_inf_iff, mem_levelSet, ← hcw]
    have hTne : ({x | x ∈ S ∧ f x = μ} : Set (Bits n)).Nonempty := ⟨x₁, hx₁, hfx₁⟩
    obtain ⟨_, h2⟩ := zpp _ z hz _ hTne q hφ
    refine ⟨S ⊓ levelSet w c μ, q, ?_, hq, Complex.arg z, ?_⟩
    · rw [← hT]; exact ⟨x₁, hx₁, hfx₁⟩
    · rw [← hT]; exact h2
  · intro μ _
    obtain ⟨g, ⟨p, hp, hpg⟩, hgΔ⟩ := h2b
    obtain ⟨_, θ, hθ⟩ := partD S hS q m₀ hm g hgΔ μ
    refine ⟨S, fun x => q x + (-(-1 : ZMod 8) ^ μ.val) * p x, hS, ?_, θ, ?_⟩
    · have h1 := third_smul (-(-1 : ZMod 8) ^ μ.val).val p hp
      rw [ZMod.natCast_zmod_val] at h1
      exact third_add _ _ hq h1
    · rw [hθ]
      congr 1
      apply ppVec_congr
      intro x hx
      rw [hpg x hx]
      ring
  · intro μ _
    obtain ⟨h, d, hh, hd, hhΔ⟩ := h2c
    obtain ⟨_, θ, hθ⟩ := partE S hS q m₀ hm h d hd hhΔ μ
    obtain ⟨c, w, hcw⟩ := hh
    refine ⟨S, fun x => q x + (4 * bitCast μ - d) * bitCast (h x), hS, ?_, θ, hθ⟩
    have e : (fun x => (4 * bitCast μ - d) * (bitCast (h x) : ZMod 8)) =
        fun x => (4 * bitCast μ - d) * bitCast (c + dot w x) := by
      funext x
      rw [hcw]
    have h1 := P3_third _ (P3_smul (4 * bitCast μ - d) (P3_affine c w))
    rw [← e] at h1
    exact third_add _ _ hq h1

lemma delta_cliff {n : ℕ} (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (m : Bits n) :
    ∃ r : ZMod 8, IsCliffordPP (dderiv m q) ∧ ∀ x, ∃ t : ZMod 8, dderiv m q x = r + 2 * t := by
  have hk : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
  obtain ⟨r, qv, hqv, hΔ⟩ := (theorem_A_2 3 (by norm_num) q hk).1 m
  refine ⟨r, ?_, fun x => ⟨_, hΔ x⟩⟩
  have hpar : IsParityPP 2 qv := ((theorem_A_1 (n := n) 2 (by norm_num)).1 qv).mp hqv
  obtain ⟨a₀, a, hfa⟩ := hpar
  have hterm : ∀ (c : ZMod 4) (p : ZMod 2), phi2 (c * bitCast p) =
      ((c.val : ℕ) : ZMod 8) * (2 * bitCast p) := by decide
  have e : dderiv m q = fun y => r + (phi2 a₀ +
      ∑ u ∈ Finset.univ.filter (fun u : Bits n => u ≠ 0),
        (((a u).val : ℕ) : ZMod 8) * (2 * bitCast (dot u y))) := by
    funext y
    rw [hΔ y]
    congr 1
    have h1 : (2 : ZMod 8) * (((qv y).val : ℕ) : ZMod 8) = phi2 (qv y) := rfl
    rw [h1, hfa y, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact hterm (a u) (dot u y)
  rw [e]
  exact cliff_add _ _ (cliff_zero r) (cliff_add _ _ (cliff_zero _)
    (cliff_sum _ _ fun u _ => cliff_smul _ _ (cliff_parity u)))

open Classical in
lemma proj_gen {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (μ : ZMod 2) (y : Bits n) :
    (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) y =
      if y ∈ S then ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) * w8 (q y) *
        ((1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y))) else 0 := by
  classical
  rw [projXa, ppVec_apply', ppVec_apply']
  by_cases hy : y ∈ S
  · have hym : y + m₀ ∈ S := (mem_T_add S (m₀) hm y).mpr hy
    rw [if_pos (show y ∈ (S : Set (Bits n)) from hy), if_pos (show y + m₀ ∈ (S : Set (Bits n)) from hym),
      if_pos hy]
    have hq : q (y + m₀) = q y + dderiv (m₀) q y := by unfold dderiv; ring
    rw [hq, w8_add]
    ring
  · have hym : y + m₀ ∉ S := fun h => hy ((mem_T_add S (m₀) hm y).mp h)
    rw [if_neg (show y ∉ (S : Set (Bits n)) from hy),
      if_neg (show y + m₀ ∉ (S : Set (Bits n)) from hym), if_neg hy]
    ring

open Classical in
lemma pp_struct {n : ℕ} (φ : Bits n → ℂ) (hφ : φ ≠ 0) (S' : AffineSubspace (ZMod 2) (Bits n))
    (q' : Bits n → ZMod 8) (h : IsPPRep (DCPSim.normalize φ) S' q') :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ y, φ y = if y ∈ S' then C * w8 (q' y) else 0 := by
  classical
  obtain ⟨hne, _, θ, hθ⟩ := h
  have hv := vnorm_pos hφ
  have hφeq : φ = ((vnorm φ : ℝ) : ℂ) • DCPSim.normalize φ := by
    unfold DCPSim.normalize
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hv.ne'), one_smul]
  have hN := sqrt_ncard_ne _ hne
  refine ⟨((vnorm φ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) *
    ((Real.sqrt ((S' : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ), ?_, fun y => ?_⟩
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hv.ne') (Complex.exp_ne_zero _)) ?_
    exact inv_ne_zero (by exact_mod_cast hN)
  · conv_lhs => rw [hφeq, hθ]
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ppVec_apply']
    by_cases hy : y ∈ S'
    · rw [if_pos (show y ∈ (S' : Set (Bits n)) from hy), if_pos hy]
      ring
    · rw [if_neg (show y ∉ (S' : Set (Bits n)) from hy), if_neg hy]
      ring

lemma K_ne {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty) :
    ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) ≠ 0 :=
  inv_ne_zero (sqrt_ncard_ne _ hS)

lemma w8_ne (k : ZMod 8) : w8 k ≠ 0 := by
  intro h
  have := norm_w8 k
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Under compatibility, the post-measurement amplitudes have constant modulus on the support. -/
lemma mag_eq {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (hC : MeasCompatible (Xs m₀) (ppVec (S : Set (Bits n)) q))
    (μ : ZMod 2) (y₁ y₂ : Bits n) (h₁ : y₁ ∈ S) (h₂ : y₂ ∈ S)
    (hF₁ : 1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y₁) ≠ 0)
    (hF₂ : 1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y₂) ≠ 0) :
    ‖1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y₁)‖ =
      ‖1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y₂)‖ := by
  classical
  have hS : (S : Set (Bits n)).Nonempty := ⟨y₁, h₁⟩
  have hK := K_ne S hS
  have hP1 : (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) y₁ ≠ 0 := by
    rw [proj_gen S q m₀ hm μ y₁, if_pos h₁]
    exact mul_ne_zero (mul_ne_zero hK (w8_ne _)) (mul_ne_zero (by norm_num) hF₁)
  have hP2 : (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) y₂ ≠ 0 := by
    rw [proj_gen S q m₀ hm μ y₂, if_pos h₂]
    exact mul_ne_zero (mul_ne_zero hK (w8_ne _)) (mul_ne_zero (by norm_num) hF₂)
  have hne : (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) ≠ 0 := by
    intro h; rw [h] at hP1; exact hP1 rfl
  obtain ⟨S', q', hrep⟩ := hC μ hne
  obtain ⟨C, hC0, hCy⟩ := pp_struct _ hne S' q' hrep
  have hy1 : y₁ ∈ S' := by
    by_contra h; rw [hCy, if_neg h] at hP1; exact hP1 rfl
  have hy2 : y₂ ∈ S' := by
    by_contra h; rw [hCy, if_neg h] at hP2; exact hP2 rfl
  have e1 := hCy y₁
  have e2 := hCy y₂
  rw [if_pos hy1, proj_gen S q m₀ hm μ y₁, if_pos h₁] at e1
  rw [if_pos hy2, proj_gen S q m₀ hm μ y₂, if_pos h₂] at e2
  have n1 := congrArg norm e1
  have n2 := congrArg norm e2
  simp only [norm_mul, norm_w8, mul_one] at n1 n2
  have hKn : ‖((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hK
  have h12 : ‖(1 / 2 : ℂ)‖ ≠ 0 := by norm_num
  have key : ‖((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ)‖ * ‖(1 / 2 : ℂ)‖ *
      ‖1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y₁)‖ =
      ‖((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ)‖ * ‖(1 / 2 : ℂ)‖ *
      ‖1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y₂)‖ := by
    linarith [n1, n2]
  exact mul_left_cancel₀ (mul_ne_zero hKn h12) key

/-- Under compatibility with full support, the phases differ from a third-order one. -/
lemma phase_rel {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty)
    (q : Bits n → ZMod 8) (m₀ : Bits n)
    (hm : m₀ ∈ S.direction) (hC : MeasCompatible (Xs m₀) (ppVec (S : Set (Bits n)) q))
    (μ : ZMod 2) (hF : ∀ y ∈ S, 1 + (-1 : ℂ) ^ μ.val * w8 (dderiv (m₀) q y) ≠ 0) :
    ∃ (q' : Bits n → ZMod 8) (C : ℂ), IsThirdOrderPP q' ∧ C ≠ 0 ∧ ∀ y ∈ S,
      (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) y = C * w8 (q' y) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hS
  have hK := K_ne S ⟨y₀, hy₀⟩
  have hP : ∀ y ∈ S, (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) y ≠ 0 := by
    intro y hy
    rw [proj_gen S q m₀ hm μ y, if_pos hy]
    exact mul_ne_zero (mul_ne_zero hK (w8_ne _)) (mul_ne_zero (by norm_num) (hF y hy))
  have hne : (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) ≠ 0 := by
    intro h; have := hP y₀ hy₀; rw [h] at this; exact this rfl
  obtain ⟨S', q', hrep⟩ := hC μ hne
  have hq' := hrep.2.1
  obtain ⟨C, hC0, hCy⟩ := pp_struct _ hne S' q' hrep
  refine ⟨q', C, hq', hC0, fun y hy => ?_⟩
  have hy' : y ∈ S' := by
    by_contra h; have := hP y hy; rw [hCy, if_neg h] at this; exact this rfl
  rw [hCy, if_pos hy']

noncomputable def cosv (k : ZMod 8) : ℝ := Real.cos ((k.val : ℝ) * Real.pi / 4)

lemma cosv_vals :
    cosv 0 = 1 ∧ cosv 1 = Real.sqrt 2 / 2 ∧ cosv 2 = 0 ∧ cosv 3 = -(Real.sqrt 2 / 2) ∧
    cosv 4 = -1 ∧ cosv 5 = -(Real.sqrt 2 / 2) ∧ cosv 6 = 0 ∧ cosv 7 = Real.sqrt 2 / 2 := by
  have v0 : (0 : ZMod 8).val = 0 := rfl
  have v1 : (1 : ZMod 8).val = 1 := rfl
  have v2 : (2 : ZMod 8).val = 2 := rfl
  have v3 : (3 : ZMod 8).val = 3 := rfl
  have v4 : (4 : ZMod 8).val = 4 := rfl
  have v5 : (5 : ZMod 8).val = 5 := rfl
  have v6 : (6 : ZMod 8).val = 6 := rfl
  have v7 : (7 : ZMod 8).val = 7 := rfl
  unfold cosv
  rw [v0, v1, v2, v3, v4, v5, v6, v7]
  have c1 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  refine ⟨by simp, by rw [show ((1 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 by push_cast; ring, c1], ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by push_cast; ring, Real.cos_pi_sub, c1]
  · rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by push_cast; ring, Real.cos_pi]
  · rw [show ((5 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by push_cast; ring, Real.cos_add_pi, c1]
  · rw [show ((6 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by push_cast; ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  · rw [show ((7 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by push_cast; ring,
      Real.cos_two_pi_sub, c1]

lemma norm_F_sq (μ : ZMod 2) (k : ZMod 8) :
    ‖(1 : ℂ) + (-1 : ℂ) ^ μ.val * w8 k‖ ^ 2 = 2 * (1 + (-1 : ℝ) ^ μ.val * cosv k) := by
  have h := norm_2c_sq μ k
  rw [norm_mul, mul_pow] at h
  have h2 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [h2] at h
  unfold cosv
  linarith

lemma cosv_eq_of_mag (μ : ZMod 2) (k k' : ZMod 8)
    (h : ‖(1 : ℂ) + (-1 : ℂ) ^ μ.val * w8 k‖ = ‖(1 : ℂ) + (-1 : ℂ) ^ μ.val * w8 k'‖) :
    (-1 : ℝ) ^ μ.val * cosv k = (-1 : ℝ) ^ μ.val * cosv k' := by
  have h1 := norm_F_sq μ k
  have h2 := norm_F_sq μ k'
  rw [h] at h1
  linarith

lemma F_ne (μ : ZMod 2) (k : ZMod 8) (h : 1 + (-1 : ℝ) ^ μ.val * cosv k ≠ 0) :
    (1 : ℂ) + (-1 : ℂ) ^ μ.val * w8 k ≠ 0 := by
  intro h0
  have := norm_F_sq μ k
  rw [h0, norm_zero] at this
  apply h
  linarith

lemma sqrt2_pos' : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

lemma odd_pm (d d' : ZMod 8) (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7)
    (hd' : d' = 1 ∨ d' = 3 ∨ d' = 5 ∨ d' = 7) (h : cosv d = cosv d') : d' = d ∨ d' = -d := by
  obtain ⟨_, c1, _, c3, _, c5, _, c7⟩ := cosv_vals
  have hs := sqrt2_pos'
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    first
    | (left; rfl)
    | (right; decide)
    | (exfalso; rw [c1, c3] at h; linarith)
    | (exfalso; rw [c1, c5] at h; linarith)
    | (exfalso; rw [c3, c1] at h; linarith)
    | (exfalso; rw [c3, c7] at h; linarith)
    | (exfalso; rw [c5, c1] at h; linarith)
    | (exfalso; rw [c5, c7] at h; linarith)
    | (exfalso; rw [c7, c3] at h; linarith)
    | (exfalso; rw [c7, c5] at h; linarith)

lemma four_bitCast_inj (s t : ZMod 2) (h : (4 : ZMod 8) * bitCast s = 4 * bitCast t) : s = t := by
  revert s t; decide

lemma zmod2_id_e (a b c : ZMod 2) : a + b + (a + c) + a = a + (b + c) := by
  revert a b c; decide

lemma half_cliff_affine {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (y₀ : Bits n) (hy₀ : y₀ ∈ S)
    (t : Bits n → ZMod 2) (C : Bits n → ZMod 8) (hC : IsCliffordPP C)
    (h2 : ∀ y ∈ S, 2 * bitCast (t y) = C y) :
    ∃ h : Bits n → ZMod 2, IsAffineF2 h ∧ ∀ y ∈ S, h y = t y := by
  obtain ⟨d₀, α, β, hCf⟩ := hC
  set σ : Bits n := fun i => (((α i).val : ℕ) : ZMod 2) with hσ
  have e2 : ∀ (c : ZMod 4) (b : ZMod 2), (4 : ZMod 8) * bitCast (((c.val : ℕ) : ZMod 2) * b) =
      2 * (2 * (((c.val : ℕ) : ZMod 8) * bitCast b)) := by decide
  have key : ∀ y ∈ S, 4 * bitCast (t y) = 2 * d₀ + ∑ i, 4 * bitCast (σ i * y i) := by
    intro y hy
    have e1 : (4 : ZMod 8) * bitCast (t y) = 2 * (2 * bitCast (t y)) := by ring
    rw [e1, h2 y hy, hCf y]
    have hs : ∑ i, (4 : ZMod 8) * bitCast (σ i * y i) =
        2 * (2 * ∑ i, ((α i).val : ZMod 8) * bitCast (y i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact e2 (α i) (y i)
    rw [hs]
    have h8 : ∀ z : ZMod 8, 8 * z = 0 := fun z => by rw [show (8 : ZMod 8) = 0 from rfl, zero_mul]
    linear_combination h8 (∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (y i) *
      bitCast (y j) else 0))
  set A : ZMod 2 := t y₀ + dot σ y₀ with hA
  refine ⟨fun y => A + dot σ y, ⟨A, σ, fun y => rfl⟩, fun y hy => ?_⟩
  apply four_bitCast_inj
  have hdot : ∀ z : Bits n, (4 : ZMod 8) * bitCast (dot σ z) = ∑ i, 4 * bitCast (σ i * z i) := by
    intro z
    unfold dot
    exact four_bitCast_sum _ _
  have h8 : ∀ z : ZMod 8, 8 * z = 0 := fun z => by rw [show (8 : ZMod 8) = 0 from rfl, zero_mul]
  show (4 : ZMod 8) * bitCast (A + dot σ y) = 4 * bitCast (t y)
  rw [bitCast_add_four, hA, bitCast_add_four, hdot, hdot, key y₀ hy₀, key y hy]
  have hs : ∑ i, (4 : ZMod 8) * bitCast (σ i * y₀ i) = 4 * ∑ i, bitCast (σ i * y₀ i) := by
    rw [Finset.mul_sum]
  rw [hs]
  linear_combination h8 (∑ i, bitCast (σ i * y₀ i))

lemma bits_id3 {n : ℕ} (x y z : Bits n) :
    x + y + (x + y + z) = z ∧ x + z + (x + y + z) = y ∧ y + z + (x + y + z) = x := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp only [Pi.add_apply] <;> generalize x i = a <;>
    generalize y i = b <;> generalize z i = c <;> revert a b c <;> decide

lemma add3_mem {n : ℕ} (A : AffineSubspace (ZMod 2) (Bits n)) {p₁ p₂ p₃ : Bits n} (h1 : p₁ ∈ A)
    (h2 : p₂ ∈ A) (h3 : p₃ ∈ A) : p₁ + p₂ + p₃ ∈ A := by
  have := AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction h1 h2) h3
  rw [vsub_eq_sub, vadd_eq_add] at this
  have hn : -p₂ = p₂ := neg_eq_of_add_eq_zero_left (add_self_bits p₂)
  rw [sub_eq_add_neg, hn] at this
  exact this

lemma four_of_levels {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (f : Bits n → ZMod 2)
    (A0 A1 : AffineSubspace (ZMod 2) (Bits n)) (hA0 : ∀ y, y ∈ A0 ↔ y ∈ S ∧ f y = 0)
    (hA1 : ∀ y, y ∈ A1 ↔ y ∈ S ∧ f y = 1) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, f x + f y + f z + f (x + y + z) = 0 := by
  have key : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S, f p₁ = f p₂ → f p₂ = f p₃ →
      f (p₁ + p₂ + p₃) = f p₁ := by
    intro p₁ h1 p₂ h2 p₃ h3 e12 e23
    rcases zmod2_cases (f p₁) with hf | hf
    · have hm := add3_mem A0 ((hA0 _).mpr ⟨h1, hf⟩) ((hA0 _).mpr ⟨h2, by rw [← e12, hf]⟩)
        ((hA0 _).mpr ⟨h3, by rw [← e23, ← e12, hf]⟩)
      rw [((hA0 _).mp hm).2, hf]
    · have hm := add3_mem A1 ((hA1 _).mpr ⟨h1, hf⟩) ((hA1 _).mpr ⟨h2, by rw [← e12, hf]⟩)
        ((hA1 _).mpr ⟨h3, by rw [← e23, ← e12, hf]⟩)
      rw [((hA1 _).mp hm).2, hf]
  intro x hx y hy z hz
  have hw : x + y + z ∈ S := add3_mem S hx hy hz
  obtain ⟨i1, i2, i3⟩ := bits_id3 x y z
  have k1 := key x hx y hy z hz
  have k2 := key x hx y hy _ hw
  have k3 := key x hx z hz _ hw
  have k4 := key y hy z hz _ hw
  rw [i1] at k2
  rw [i2] at k3
  rw [i3] at k4
  generalize f (x + y + z) = fw at k1 k2 k3 k4 ⊢
  generalize f x = fx at k1 k2 k3 k4 ⊢
  generalize f y = fy at k1 k2 k3 k4 ⊢
  generalize f z = fz at k1 k2 k3 k4 ⊢
  revert fw fx fy fz
  decide

lemma affine_of_four {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (y₀ : Bits n) (hy₀ : y₀ ∈ S)
    (f : Bits n → ZMod 2)
    (h4 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, f x + f y + f z + f (x + y + z) = 0) :
    ∃ g : Bits n → ZMod 2, IsAffineF2 g ∧ ∀ x ∈ S, g x = f x := by
  have hmem : ∀ v : S.direction, y₀ + (v : Bits n) ∈ S := fun v => by
    have := AffineSubspace.vadd_mem_of_mem_direction v.2 hy₀
    rwa [vadd_eq_add, add_comm] at this
  have hadd : ∀ v w : S.direction, f (y₀ + ((v + w : S.direction) : Bits n)) + f y₀ =
      (f (y₀ + (v : Bits n)) + f y₀) + (f (y₀ + (w : Bits n)) + f y₀) := by
    intro v w
    have h := h4 (y₀ + v) (hmem v) (y₀ + w) (hmem w) y₀ hy₀
    have e : y₀ + (v : Bits n) + (y₀ + w) + y₀ = y₀ + ((v + w : S.direction) : Bits n) := by
      rw [Submodule.coe_add]
      funext i
      simp only [Pi.add_apply]
      exact zmod2_id_e _ _ _
    rw [e] at h
    linear_combination h - zmod2_add_self (f (y₀ + (v : Bits n))) -
      zmod2_add_self (f (y₀ + (w : Bits n))) - zmod2_add_self (f y₀)
  let L : S.direction →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => f (y₀ + (v : Bits n)) + f y₀
      map_add' := hadd
      map_smul' := fun c v => by
        rcases zmod2_cases c with rfl | rfl
        · simp only [zero_smul, Submodule.coe_zero, add_zero, RingHom.id_apply, smul_eq_mul, zero_mul]
          exact zmod2_add_self _
        · simp only [one_smul, RingHom.id_apply] }
  obtain ⟨G, hG⟩ := LinearMap.exists_extend L
  refine ⟨fun x => (f y₀ + G y₀) + G x, ⟨f y₀ + G y₀, fun i => G (eb i), fun x => ?_⟩,
    fun x hx => ?_⟩
  · show (f y₀ + G y₀) + G x = (f y₀ + G y₀) + dot (fun i => G (eb i)) x
    rw [← dual_to_dot G x]
  · have hv : x - y₀ ∈ S.direction := by
      have := AffineSubspace.vsub_mem_direction hx hy₀
      rwa [vsub_eq_sub] at this
    have h1 := congrArg (fun F => F ⟨x - y₀, hv⟩) hG
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
    have h2 : L ⟨x - y₀, hv⟩ = f x + f y₀ := by
      show f (y₀ + (x - y₀)) + f y₀ = f x + f y₀
      rw [add_sub_cancel]
    rw [h2, map_sub] at h1
    show (f y₀ + G y₀) + G x = f x
    linear_combination h1 + zmod2_add_self (f y₀) + zmod2_add_self (G y₀)
  
lemma half_sign (μ t : ZMod 2) :
    (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * (-1 : ℂ) ^ t.val) = if t = μ then 1 else 0 := by
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp only [v0, v1, pow_zero, pow_one] <;> norm_num

lemma compat_fwd {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n)) (hS : (S : Set (Bits n)).Nonempty)
    (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (m₀ : Bits n) (hm : m₀ ∈ S.direction)
    (hC : MeasCompatible (Xs m₀) (ppVec (S : Set (Bits n)) q)) :
    Case2aRep S q (m₀) ∨ Case2bRep S q (m₀) ∨ Case2cRep S q (m₀) := by
  classical
  obtain ⟨r, hcl, hpar⟩ := delta_cliff q hq (m₀)
  obtain ⟨y₀, hy₀⟩ := hS
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := cosv_vals
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have hK := K_ne S ⟨y₀, hy₀⟩
  by_cases hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7
  · -- odd case: (2c)
    have hodd : ∀ y, dderiv (m₀) q y = 1 ∨ dderiv (m₀) q y = 3 ∨ dderiv (m₀) q y = 5 ∨
        dderiv (m₀) q y = 7 := by
      intro y
      obtain ⟨t, ht⟩ := hpar y
      rw [ht]
      clear ht
      rcases hr with rfl | rfl | rfl | rfl <;> revert t <;> decide
    set d := dderiv (m₀) q y₀ with hd
    have hd4 : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := hodd y₀
    have hFodd : ∀ y, (1 : ℂ) + (-1 : ℂ) ^ (0 : ZMod 2).val * w8 (dderiv (m₀) q y) ≠ 0 := by
      intro y h
      apply z2c_ne 0 (dderiv (m₀) q y) (hodd y)
      rw [h, mul_zero]
    have hpm : ∀ y ∈ S, dderiv (m₀) q y = d ∨ dderiv (m₀) q y = -d := by
      intro y hy
      have hmag := mag_eq S q m₀ hm hC 0 y₀ y hy₀ hy (hFodd y₀) (hFodd y)
      have hc := cosv_eq_of_mag 0 _ _ hmag
      simp only [v0, pow_zero, one_mul] at hc
      exact odd_pm d _ hd4 (hodd y) hc
    set hraw : Bits n → ZMod 2 := fun y => if dderiv (m₀) q y = d then 0 else 1 with hhraw
    have hΔh : ∀ y ∈ S, dderiv (m₀) q y = (-1 : ZMod 8) ^ (hraw y).val * d := by
      intro y hy
      by_cases he : dderiv (m₀) q y = d
      · simp only [hhraw, if_pos he, v0, pow_zero, one_mul]
        exact he
      · simp only [hhraw, if_neg he, v1, pow_one]
        rcases hpm y hy with h | h
        · exact absurd h he
        · rw [h]; ring
    have hCcl : IsCliffordPP (fun y => 1 + (((-d).val : ℕ) : ZMod 8) * dderiv (m₀) q y) :=
      cliff_add _ _ (cliff_zero 1) (cliff_smul _ _ hcl)
    have h2C : ∀ y ∈ S, 2 * bitCast (hraw y) = 1 + (((-d).val : ℕ) : ZMod 8) * dderiv (m₀) q y := by
      intro y hy
      rw [ZMod.natCast_zmod_val]
      by_cases he : dderiv (m₀) q y = d
      · simp only [hhraw, if_pos he]
        rw [he]
        rcases hd4 with h | h | h | h <;> rw [h] <;> decide
      · simp only [hhraw, if_neg he]
        rcases hpm y hy with h | h
        · exact absurd h he
        · rw [h]
          rcases hd4 with h' | h' | h' | h' <;> rw [h'] <;> decide
    obtain ⟨h, hh, hhe⟩ := half_cliff_affine S y₀ hy₀ hraw _ hCcl h2C
    exact Or.inr (Or.inr ⟨h, d, hh, hd4, fun x hx => by rw [hhe x hx]; exact hΔh x hx⟩)
  · -- even case
    have heven : ∀ y, dderiv (m₀) q y = 0 ∨ dderiv (m₀) q y = 2 ∨ dderiv (m₀) q y = 4 ∨
        dderiv (m₀) q y = 6 := by
      intro y
      obtain ⟨t, ht⟩ := hpar y
      rw [ht]
      clear ht
      have hr' : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by
        revert hr; generalize r = k; revert k; decide
      rcases hr' with rfl | rfl | rfl | rfl <;> revert t <;> decide
    have hnomix : ¬ ((∃ y ∈ S, dderiv (m₀) q y = 0 ∨ dderiv (m₀) q y = 4) ∧
        (∃ y ∈ S, dderiv (m₀) q y = 2 ∨ dderiv (m₀) q y = 6)) := by
      rintro ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
      rcases h1 with h1 | h1
      · have hF1 := F_ne 0 (dderiv (m₀) q y₁) (by rw [h1, c0, v0]; norm_num)
        have hF2 := F_ne 0 (dderiv (m₀) q y₂)
          (by rcases h2 with h2 | h2 <;> rw [h2] <;> simp [c2, c6, v0])
        have hc := cosv_eq_of_mag 0 _ _ (mag_eq S q m₀ hm hC 0 y₁ y₂ hy₁ hy₂ hF1 hF2)
        rw [h1, c0] at hc
        rcases h2 with h2 | h2 <;> rw [h2] at hc <;> simp [c2, c6, v0] at hc
      · have hF1 := F_ne 1 (dderiv (m₀) q y₁) (by rw [h1, c4, v1]; norm_num)
        have hF2 := F_ne 1 (dderiv (m₀) q y₂)
          (by rcases h2 with h2 | h2 <;> rw [h2] <;> simp [c2, c6, v1])
        have hc := cosv_eq_of_mag 1 _ _ (mag_eq S q m₀ hm hC 1 y₁ y₂ hy₁ hy₂ hF1 hF2)
        rw [h1, c4] at hc
        rcases h2 with h2 | h2 <;> rw [h2] at hc <;> simp [c2, c6, v1] at hc
    by_cases hA : ∃ y ∈ S, dderiv (m₀) q y = 0 ∨ dderiv (m₀) q y = 4
    · -- (2a)
      have hall : ∀ y ∈ S, dderiv (m₀) q y = 0 ∨ dderiv (m₀) q y = 4 := by
        intro y hy
        rcases heven y with h | h | h | h
        · exact Or.inl h
        · exact absurd ⟨hA, ⟨y, hy, Or.inl h⟩⟩ hnomix
        · exact Or.inr h
        · exact absurd ⟨hA, ⟨y, hy, Or.inr h⟩⟩ hnomix
      set fraw : Bits n → ZMod 2 := fun y => if dderiv (m₀) q y = 4 then 1 else 0 with hfraw
      have hΔf : ∀ y ∈ S, dderiv (m₀) q y = 4 * bitCast (fraw y) := by
        intro y hy
        rcases hall y hy with h | h
        · simp only [hfraw, h, show (0 : ZMod 8) ≠ 4 by decide, if_false]
          decide
        · simp only [hfraw, h, if_true]
          decide
      left
      suffices hex : ∃ f : Bits n → ZMod 2, IsAffineF2 f ∧ ∀ x ∈ S, f x = fraw x by
        obtain ⟨f, hf, hfe⟩ := hex
        exact ⟨f, hf, fun x hx => by rw [hfe x hx]; exact hΔf x hx⟩
      have hPy : ∀ (μ : ZMod 2) (z : Bits n),
          (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) z ≠ 0 ↔ z ∈ S ∧ fraw z = μ := by
        intro μ z
        rw [proj_gen S q m₀ hm μ z]
        by_cases hz : z ∈ S
        · rw [if_pos hz, hΔf z hz, w8_four_bitCast, half_sign]
          by_cases hfz : fraw z = μ
          · rw [if_pos hfz, mul_one]
            exact ⟨fun _ => ⟨hz, hfz⟩, fun _ => mul_ne_zero hK (w8_ne _)⟩
          · rw [if_neg hfz, mul_zero]
            exact ⟨fun h => absurd rfl h, fun h => absurd h.2 hfz⟩
        · rw [if_neg hz]
          exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hz⟩
      have hlev : ∀ μ : ZMod 2, (∃ y ∈ S, fraw y = μ) →
          ∃ A : AffineSubspace (ZMod 2) (Bits n), ∀ y, y ∈ A ↔ y ∈ S ∧ fraw y = μ := by
        rintro μ ⟨y, hy, hyμ⟩
        have hne : (pauliProj (Xs m₀) μ).mulVec (ppVec (S : Set (Bits n)) q) ≠ 0 := by
          intro h
          have := (hPy μ y).mpr ⟨hy, hyμ⟩
          rw [h] at this
          exact this rfl
        obtain ⟨S', q', hrep⟩ := hC μ hne
        obtain ⟨C, hC0, hCy⟩ := pp_struct _ hne S' q' hrep
        refine ⟨S', fun z => ?_⟩
        rw [← hPy μ z, hCy z]
        constructor
        · intro hz
          rw [if_pos hz]
          exact mul_ne_zero hC0 (w8_ne _)
        · intro h
          by_contra hz
          rw [if_neg hz] at h
          exact h rfl
      by_cases hc0 : ∀ y ∈ S, fraw y = fraw y₀
      · exact ⟨fun _ => fraw y₀, ⟨fraw y₀, 0, fun x => by simp [dot]⟩, fun x hx => (hc0 x hx).symm⟩
      · push Not at hc0
        obtain ⟨y₁, hy₁, hne⟩ := hc0
        have hex0 : ∃ y ∈ S, fraw y = 0 := by
          rcases zmod2_cases (fraw y₀) with h | h
          · exact ⟨y₀, hy₀, h⟩
          · refine ⟨y₁, hy₁, ?_⟩
            rcases zmod2_cases (fraw y₁) with h' | h'
            · exact h'
            · exact absurd (h'.trans h.symm) hne
        have hex1 : ∃ y ∈ S, fraw y = 1 := by
          rcases zmod2_cases (fraw y₀) with h | h
          · refine ⟨y₁, hy₁, ?_⟩
            rcases zmod2_cases (fraw y₁) with h' | h'
            · exact absurd (h'.trans h.symm) hne
            · exact h'
          · exact ⟨y₀, hy₀, h⟩
        obtain ⟨A0, hA0⟩ := hlev 0 hex0
        obtain ⟨A1, hA1⟩ := hlev 1 hex1
        exact affine_of_four S y₀ hy₀ fraw (four_of_levels S fraw A0 A1 hA0 hA1)
    · -- (2b)
      push Not at hA
      have hall : ∀ y ∈ S, dderiv (m₀) q y = 2 ∨ dderiv (m₀) q y = 6 := by
        intro y hy
        obtain ⟨h0, h4⟩ := hA y hy
        rcases heven y with h | h | h | h
        · exact absurd h h0
        · exact Or.inl h
        · exact absurd h h4
        · exact Or.inr h
      set graw : Bits n → ZMod 2 := fun y => if dderiv (m₀) q y = 6 then 1 else 0 with hgraw
      have hΔg : ∀ y ∈ S, dderiv (m₀) q y = 2 + 4 * bitCast (graw y) := by
        intro y hy
        rcases hall y hy with h | h
        · simp only [hgraw, h, show (2 : ZMod 8) ≠ 6 by decide, if_false]
          decide
        · simp only [hgraw, h, if_true]
          decide
      right; left
      refine ⟨graw, ?_, hΔg⟩
      have hF : ∀ y ∈ S, (1 : ℂ) + (-1 : ℂ) ^ (0 : ZMod 2).val * w8 (dderiv (m₀) q y) ≠ 0 := by
        intro y hy
        exact F_ne 0 _ (by rcases hall y hy with h | h <;> rw [h] <;> simp [c2, c6, v0])
      obtain ⟨q', C, hq', hC0, hCy⟩ := phase_rel S ⟨y₀, hy₀⟩ q m₀ hm hC 0 hF
      have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 := inv_sqrt2_ne
      have hrel : ∀ y ∈ S, ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) *
          w8 (q y + (1 - 2 * bitCast (graw y)) - q' y) = C := by
        intro y hy
        have e := hCy y hy
        rw [proj_gen S q m₀ hm 0 y, if_pos hy, hΔg y hy] at e
        have hh := half_identity 0 (graw y)
        rw [zero_add] at hh
        rw [hh] at e
        rw [show q y + (1 - 2 * bitCast (graw y)) - q' y =
          q y + (1 - 2 * bitCast (graw y)) + -q' y by ring, w8_add, w8_add (q y)]
        have hw : w8 (q' y) * w8 (-q' y) = 1 := by rw [← w8_add, add_neg_cancel, w8_zero]
        linear_combination (w8 (-q' y)) * e + C * hw
      have hconst : ∀ y ∈ S, q y + (1 - 2 * bitCast (graw y)) - q' y =
          q y₀ + (1 - 2 * bitCast (graw y₀)) - q' y₀ := by
        intro y hy
        apply w8_inj
        exact mul_left_cancel₀ (mul_ne_zero hK hs2) ((hrel y hy).trans (hrel y₀ hy₀).symm)
      set E := q y₀ + (1 - 2 * bitCast (graw y₀)) - q' y₀ with hE
      refine ⟨fun y => q y + 1 + ((7 : ℕ) : ZMod 8) * q' y + 7 * E, ?_, fun x hx => ?_⟩
      · have h1 := third_add _ _ hq (third_const (n := n) 1)
        have h2 := third_add _ _ h1 (third_smul 7 q' hq')
        exact third_add _ _ h2 (third_const _)
      · have hc := hconst x hx
        have h8 : ∀ z : ZMod 8, 8 * z = 0 := fun z => by
          rw [show (8 : ZMod 8) = 0 from rfl, zero_mul]
        show q x + 1 + ((7 : ℕ) : ZMod 8) * q' x + 7 * E = 2 * bitCast (graw x)
        push_cast
        linear_combination (-7 : ZMod 8) * hc + h8 (q x + 1 - 2 * bitCast (graw x))

end P2M_T1g

namespace P2M_S3

open P2M_thm7 P2M_T1g

/-- The linear map `y ↦ y + y_a (m + e_a)` implemented by `C_m`. -/
def LcLin {n : ℕ} (m : Bits n) (a : Fin n) : Bits n →ₗ[ZMod 2] Bits n where
  toFun y := y + y a • (m + eb a)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c u := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma LcLin_apply {n : ℕ} (m : Bits n) (a : Fin n) (y : Bits n) :
    LcLin m a y = y + y a • (m + eb a) := rfl

lemma eb_self {n : ℕ} (a : Fin n) : (eb a : Bits n) a = 1 := by simp [eb]

lemma Lc_a {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (y : Bits n) : (LcLin m a y) a = y a := by
  rw [LcLin_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hma, eb_self]
  have : (1 : ZMod 2) + 1 = 0 := rfl
  rw [this, mul_zero, add_zero]

lemma Lc_invol {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (y : Bits n) :
    LcLin m a (LcLin m a y) = y := by
  rw [LcLin_apply (y := LcLin m a y), Lc_a m a hma, LcLin_apply, add_assoc, ← add_smul,
    zmod2_add_self, zero_smul, add_zero]

lemma Lc_m {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) : LcLin m a m = eb a := by
  rw [LcLin_apply, hma, one_smul, ← add_assoc, add_self_bits, zero_add]

lemma cnotList_mulVec {n : ℕ} (a : Fin n) (l : List (Fin n)) (hl : ∀ j ∈ l, j ≠ a)
    (ψ : Bits n → ℂ) (y : Bits n) :
    ((l.map (fun j => CNOT a j)).prod).mulVec ψ y = ψ (y + y a • (l.map eb).sum) := by
  induction l generalizing ψ y with
  | nil => simp
  | cons j l ih =>
    have hja : j ≠ a := hl j (List.mem_cons_self)
    have hl' : ∀ k ∈ l, k ≠ a := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, cnot_mulVec a j (Ne.symm hja),
      ih hl', List.map_cons, List.sum_cons]
    congr 1
    rw [cnotLin_apply]
    have h1 : ((y + Pi.single j (y a) : Bits n)) a = y a := by
      simp [Pi.single_apply, Ne.symm hja]
    rw [h1]
    have h2 : (Pi.single j (y a) : Bits n) = y a • eb j := by
      funext i
      simp [eb, Pi.single_apply]
    rw [h2, smul_add, add_assoc]

lemma sum_eb_count {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    (l.map eb).sum i = ((l.count i : ℕ) : ZMod 2) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
    by_cases h : j = i
    · subst h; simp [eb]; ring
    · have : (eb j : Bits n) i = 0 := by simp [eb, Pi.single_apply, Ne.symm h]
      rw [this]
      simp [h]

lemma cx_sum {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) :
    (((List.finRange n).filter fun j => j ≠ a ∧ m j = 1).map eb).sum = m + eb a := by
  funext i
  rw [sum_eb_count]
  have hnd : ((List.finRange n).filter fun j => j ≠ a ∧ m j = 1).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange n)
  by_cases hi : i ≠ a ∧ m i = 1
  · have hmem : i ∈ (List.finRange n).filter fun j => j ≠ a ∧ m j = 1 := by
      simp [hi.1, hi.2]
    rw [List.count_eq_one_of_mem hnd hmem]
    simp only [Pi.add_apply, eb, Pi.single_apply, if_neg hi.1, hi.2]
    simp
  · have hmem : i ∉ (List.finRange n).filter fun j => j ≠ a ∧ m j = 1 := by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hi
    rw [List.count_eq_zero_of_not_mem hmem]
    simp only [Pi.add_apply, eb, Pi.single_apply]
    by_cases hia : i = a
    · subst hia; rw [hma, if_pos rfl]; rfl
    · rw [if_neg hia]
      have : m i ≠ 1 := fun h => hi ⟨hia, h⟩
      rcases zmod2_cases (m i) with h | h
      · rw [h]; simp
      · exact absurd h this

lemma cx_mulVec {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (ψ : Bits n → ℂ) (y : Bits n) :
    (cxChain m a).mulVec ψ y = ψ (LcLin m a y) := by
  rw [cxChain, cnotList_mulVec a _ (fun j hj => (of_decide_eq_true (List.mem_filter.mp hj).2).1),
    cx_sum m a hma, LcLin_apply]

lemma mat_ext' {n : ℕ} {A B : Mat n} (h : ∀ ψ : Bits n → ℂ, A.mulVec ψ = B.mulVec ψ) : A = B := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h]

lemma cx_entry {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (y x : Bits n) :
    cxChain m a y x = if LcLin m a y = x then 1 else 0 := by
  classical
  have := cx_mulVec m a hma (Pi.single x 1) y
  have h2 : (cxChain m a).mulVec (Pi.single x 1) y = cxChain m a y x := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h2, this, Pi.single_apply]

lemma cx_star {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) : star (cxChain m a) = cxChain m a := by
  classical
  ext y x
  rw [Matrix.star_apply, cx_entry m a hma, cx_entry m a hma]
  have hiff : LcLin m a x = y ↔ LcLin m a y = x := by
    constructor
    · rintro rfl; exact Lc_invol m a hma x
    · rintro rfl; exact Lc_invol m a hma y
  by_cases h : LcLin m a y = x
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero]

lemma cx_sq {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) : cxChain m a * cxChain m a = 1 := by
  apply mat_ext'
  intro ψ
  funext y
  rw [← Matrix.mulVec_mulVec, cx_mulVec m a hma, cx_mulVec m a hma, Lc_invol m a hma,
    Matrix.one_mulVec]

lemma cx_conj {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) :
    cxChain m a * Xs m * star (cxChain m a) = Xq a := by
  rw [cx_star m a hma]
  apply mat_ext'
  intro ψ
  funext y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cx_mulVec m a hma, Xs_mulVec, cx_mulVec m a hma,
    map_add, Lc_invol m a hma, Lc_m m a hma, Xq, Xs_mulVec]

lemma cx_conj' {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) :
    cxChain m a * Xq a * cxChain m a = Xs m := by
  have h := cx_conj m a hma
  rw [cx_star m a hma] at h
  rw [← h, ← mul_assoc, ← mul_assoc, cx_sq m a hma, one_mul, mul_assoc, cx_sq m a hma, mul_one]

lemma cx_proj {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (μ : ZMod 2) :
    pauliProj (Xs m) μ = star (cxChain m a) * pauliProj (Xq a) μ * cxChain m a := by
  rw [cx_star m a hma, pauliProj, pauliProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, cx_sq m a hma, Matrix.mul_smul, Matrix.smul_mul, cx_conj' m a hma]

lemma vnorm_cx {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (χ : Bits n → ℂ) :
    vnorm ((cxChain m a).mulVec χ) = vnorm χ := by
  unfold vnorm
  congr 1
  simp only [cx_mulVec m a hma]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ (Lc_invol m a hma)) _ _ (fun y => rfl)

lemma cx_invol_vec {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (χ : Bits n → ℂ) :
    (cxChain m a).mulVec ((cxChain m a).mulVec χ) = χ := by
  rw [Matrix.mulVec_mulVec, cx_sq m a hma, Matrix.one_mulVec]

lemma normalize_cx {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (χ : Bits n → ℂ) :
    DCPSim.normalize ((cxChain m a).mulVec χ) = (cxChain m a).mulVec (DCPSim.normalize χ) := by
  unfold DCPSim.normalize
  rw [vnorm_cx m a hma, Matrix.mulVec_smul]

lemma cx_3pp {n : ℕ} (m : Bits n) (a : Fin n) (hma : m a = 1) (φ : Bits n → ℂ) (h : Is3PP φ) :
    Is3PP ((cxChain m a).mulVec φ) := by
  classical
  obtain ⟨S, q, ⟨x₀, hx₀⟩, hq, θ, hθ⟩ := h
  set S' : AffineSubspace (ZMod 2) (Bits n) := S.comap (LcLin m a).toAffineMap with hS'
  have hmem : ∀ y, y ∈ S' ↔ LcLin m a y ∈ S := fun y => by
    rw [hS', AffineSubspace.mem_comap]; rfl
  have hcard : (S' : Set (Bits n)).ncard = (S : Set (Bits n)).ncard := by
    have e : (S' : Set (Bits n)) = (LcLin m a) '' (S : Set (Bits n)) := by
      ext y
      simp only [SetLike.mem_coe, hmem, Set.mem_image]
      constructor
      · intro hy; exact ⟨LcLin m a y, hy, Lc_invol m a hma y⟩
      · rintro ⟨x, hx, rfl⟩; rwa [Lc_invol m a hma]
    rw [e]
    exact Set.ncard_image_of_injective _ (Function.Involutive.injective (Lc_invol m a hma))
  refine ⟨S', fun y => q (LcLin m a y), ⟨LcLin m a x₀, (hmem _).mpr (by rwa [Lc_invol m a hma])⟩,
    ?_, θ, ?_⟩
  · have hp3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
    have h1 := corollary_A_1 3 (by norm_num) q hp3 (LinearMap.toMatrix' (LcLin m a)) 0
    have h2 := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp h1
    have e : (fun y => q (LcLin m a y)) = fun y => q ((LinearMap.toMatrix' (LcLin m a)).mulVec y + 0) := by
      funext y; rw [add_zero, LinearMap.toMatrix'_mulVec]
    rw [e]; exact h2
  · funext y
    rw [cx_mulVec m a hma, hθ, Pi.smul_apply, Pi.smul_apply, ppVec_apply', ppVec_apply', hcard]
    by_cases hy : LcLin m a y ∈ S
    · rw [if_pos (show LcLin m a y ∈ (S : Set (Bits n)) from hy),
        if_pos (show y ∈ (S' : Set (Bits n)) from (hmem y).mpr hy)]
    · rw [if_neg (show LcLin m a y ∉ (S : Set (Bits n)) from hy),
        if_neg (show y ∉ (S' : Set (Bits n)) from fun h => hy ((hmem y).mp h))]

end P2M_S3

open P2M_T1g P2M_S3

open Classical in
/-- arXiv:2610.06811v1, Section III C, Eq. (3.13), p. 7 (X(m) measurements).
(i) For `m ≠ 0` and `a` with `m_a = 1`, `C_m = ∏_{j ≠ a, m_j = 1} CNOT_{a→j}` satisfies
`C_m X(m) C_m^† = X_a` and `(I + (−1)^μ X(m))/2 = C_m^† ((I + (−1)^μ X_a)/2) C_m` (3.13); `C_m` and
`C_m^†` preserve 3PP states, and measuring `X(m)` on a 3PP state `ψ` has the same compatibility and
outcome probabilities as measuring `X_a` on `C_m ψ`, the conditional state being `C_m^†` applied to
the conditional state of the `X_a` measurement.
(ii) Consequently, for `m ≠ 0`, Theorem 1 holds with `e_a` replaced by `m` and `Δ_{e_a}q` by
`Δ_m q`: compatibility iff (1) `m ∉ V` or `m ∈ V` and (2a), (2b) or (2c), with the same
probabilities and post-measurement states.
(iii) For `m = 0` the operator is the identity and the outcome is deterministically `+1`. -/
theorem solution {n : ℕ} :
    (∀ (m : Bits n) (a : Fin n), m ≠ 0 → m a = 1 →
      cxChain m a * Xs m * star (cxChain m a) = Xq a ∧
      (∀ μ : ZMod 2, pauliProj (Xs m) μ = star (cxChain m a) * pauliProj (Xq a) μ * cxChain m a) ∧
      ∀ ψ : Bits n → ℂ, Is3PP ψ →
        Is3PP ((cxChain m a).mulVec ψ) ∧ Is3PP ((star (cxChain m a)).mulVec ψ) ∧
        (MeasCompatible (Xs m) ψ ↔ MeasCompatible (Xq a) ((cxChain m a).mulVec ψ)) ∧
        ∀ μ : ZMod 2, measProb (Xs m) μ ψ = measProb (Xq a) μ ((cxChain m a).mulVec ψ) ∧
          postState (Xs m) μ ψ =
            (star (cxChain m a)).mulVec (postState (Xq a) μ ((cxChain m a).mulVec ψ))) ∧
    (∀ m : Bits n, m ≠ 0 → ∀ (S : AffineSubspace (ZMod 2) (Bits n)),
      (S : Set (Bits n)).Nonempty → ∀ q : Bits n → ZMod 8, IsThirdOrderPP q →
      (MeasCompatible (Xs m) (ppVec (S : Set (Bits n)) q) ↔
        (m ∉ S.direction ∨
          (m ∈ S.direction ∧ (Case2aRep S q m ∨ Case2bRep S q m ∨
            Case2cRep S q m)))) ∧
      (m ∉ S.direction → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
        ∃ q' : Bits n → ZMod 8, IsThirdOrderPP q' ∧
          (∀ x ∈ S, q' x = q x ∧ q' (x + m) = q x + 4 * bitCast μ) ∧
          ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∨ x + m ∈ S} q') ∧
      (m ∈ S.direction → ∀ f : Bits n → ZMod 2, IsAffineF2 f →
        (∀ x ∈ S, dderiv m q x = 4 * bitCast (f x)) → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            (if ∀ x ∈ S, f x ≠ μ then 0 else if ∀ x ∈ S, f x = μ then 1 else 1 / 2) ∧
          (measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) ≠ 0 →
            ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
              Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∧ f x = μ} q)) ∧
      (m ∈ S.direction → ∀ g : Bits n → ZMod 2,
        (∃ p : Bits n → ZMod 8, IsThirdOrderPP p ∧ ∀ x ∈ S, p x = 2 * bitCast (g x)) →
        (∀ x ∈ S, dderiv m q x = 2 + 4 * bitCast (g x)) → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
          ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) •
              ppVec (S : Set (Bits n)) (fun x => q x - 2 * (-1 : ZMod 8) ^ μ.val * bitCast (g x))) ∧
      (m ∈ S.direction → ∀ (h : Bits n → ZMod 2) (d : ZMod 8), IsAffineF2 h →
        (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) →
        (∀ x ∈ S, dderiv m q x = (-1 : ZMod 8) ^ (h x).val * d) → ∀ μ : ZMod 2,
        measProb (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            (1 + (-1 : ℝ) ^ μ.val * Real.cos (d.val * Real.pi / 4)) / 2 ∧
          ∃ θ : ℝ, postState (Xs m) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) •
              ppVec (S : Set (Bits n)) (fun x => q x + (4 * bitCast μ - d) * bitCast (h x)))) ∧
    (∀ ψ : Bits n → ℂ, IsUnitVec ψ →
      Xs (0 : Bits n) = 1 ∧ measProb (Xs 0) 0 ψ = 1 ∧ measProb (Xs 0) 1 ψ = 0 ∧
        postState (Xs 0) 0 ψ = ψ) := by
  refine ⟨fun m a _ hma => ?_, fun m _ S hS q hq => ?_, fun ψ hψ => ?_⟩
  · have hP : ∀ (μ : ZMod 2) (χ : Bits n → ℂ), (pauliProj (Xs m) μ).mulVec χ =
        (cxChain m a).mulVec ((pauliProj (Xq a) μ).mulVec ((cxChain m a).mulVec χ)) := by
      intro μ χ
      rw [cx_proj m a hma μ, cx_star m a hma, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hpost : ∀ (μ : ZMod 2) (χ : Bits n → ℂ), postState (Xs m) μ χ =
        (star (cxChain m a)).mulVec (postState (Xq a) μ ((cxChain m a).mulVec χ)) := by
      intro μ χ
      rw [cx_star m a hma]
      unfold postState
      rw [hP, normalize_cx m a hma]
    have h3iff : ∀ φ : Bits n → ℂ, Is3PP ((cxChain m a).mulVec φ) ↔ Is3PP φ := by
      intro φ
      constructor
      · intro h
        have := cx_3pp m a hma _ h
        rwa [cx_invol_vec m a hma] at this
      · exact cx_3pp m a hma φ
    have hne : ∀ χ : Bits n → ℂ, (cxChain m a).mulVec χ ≠ 0 ↔ χ ≠ 0 := by
      intro χ
      constructor
      · intro h hχ
        apply h
        rw [hχ, Matrix.mulVec_zero]
      · intro h hχ
        apply h
        rw [← cx_invol_vec m a hma χ, hχ, Matrix.mulVec_zero]
    refine ⟨cx_conj m a hma, cx_proj m a hma, fun ψ h3 => ⟨cx_3pp m a hma ψ h3, ?_, ?_, fun μ => ⟨?_, hpost μ ψ⟩⟩⟩
    · rw [cx_star m a hma]; exact cx_3pp m a hma ψ h3
    · unfold MeasCompatible
      refine forall_congr' fun μ => ?_
      rw [hP μ ψ, hne, hpost μ ψ, cx_star m a hma, h3iff]
    · unfold measProb
      rw [hP μ ψ, vnorm_cx m a hma]
  · refine ⟨⟨fun hC => ?_, compat_back S hS q hq m⟩, fun hm μ => partB S hS q hq m hm μ,
      fun hm f hf hΔ μ => probC S q m hm f hf hΔ μ, fun hm g _ hΔ μ => partD S hS q m hm g hΔ μ,
      fun hm h d _ hd hΔ μ => partE S hS q m hm h d hd hΔ μ⟩
    by_cases hm : m ∈ S.direction
    · exact Or.inr ⟨hm, compat_fwd S hS q hq m hm hC⟩
    · exact Or.inl hm
  · have hX0 : Xs (0 : Bits n) = 1 := by
      apply mat_ext'
      intro χ
      funext y
      rw [Xs_mulVec, add_zero, Matrix.one_mulVec]
    have hP0 : pauliProj (Xs (0 : Bits n)) 0 = 1 := by
      rw [hX0, pauliProj, show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_smul,
        show (1 : Mat n) + 1 = (2 : ℂ) • (1 : Mat n) by rw [two_smul], smul_smul]
      norm_num
    have hP1 : pauliProj (Xs (0 : Bits n)) 1 = 0 := by
      rw [hX0, pauliProj, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul, add_neg_cancel,
        smul_zero]
    have hv : vnorm ψ = 1 := hψ
    refine ⟨hX0, ?_, ?_, ?_⟩
    · rw [measProb, hP0, Matrix.one_mulVec, hv, one_pow]
    · rw [measProb, hP1, Matrix.zero_mulVec]
      simp [vnorm]
    · rw [postState, hP0, Matrix.one_mulVec]
      unfold DCPSim.normalize
      rw [hv]
      simp
