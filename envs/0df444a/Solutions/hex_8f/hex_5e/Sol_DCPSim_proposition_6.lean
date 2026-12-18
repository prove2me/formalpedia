-- Prove2me | solution 1 for DCPSim.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:57:25.333154+00:00
-- url     : https://prove2.me/submissions/e74c8805-da63-4a85-a316-0189a86fdd86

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
import Theorems.hex_f6.hex_2a.Thm_DCPSim_lemma_6
import Definitions.hex_99.hex_7d.Def_DCPSim_Howell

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


namespace P2M_prop10

open P2M_thm7

lemma mem_FixG {n : ℕ} (G : Subgroup (Mat n)ˣ) (φ : Bits n → ℂ) :
    φ ∈ FixG G ↔ ∀ g ∈ G, (g : Mat n).mulVec φ = φ := by
  constructor
  · intro h g hg
    exact h _ ⟨g, hg, rfl⟩
  · rintro h U ⟨g, hg, rfl⟩
    exact h g hg

lemma fix_closure {n : ℕ} (s : Set (Mat n)ˣ) (φ : Bits n → ℂ) :
    φ ∈ FixG (Subgroup.closure s) ↔ ∀ u ∈ s, (u : Mat n).mulVec φ = φ := by
  rw [mem_FixG]
  constructor
  · intro h u hu
    exact h u (Subgroup.subset_closure hu)
  · intro h g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact h x hx
    | one => simp
    | mul x y _ _ hx hy => rw [Units.val_mul, ← Matrix.mulVec_mulVec, hy, hx]
    | inv x _ hx =>
        conv_lhs => rw [← hx]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]

lemma vnorm_dcp {n : ℕ} (U : Mat n) (hU : IsDCP U) (φ : Bits n → ℂ) :
    vnorm (U.mulVec φ) = vnorm φ := by
  obtain ⟨d, x, _, happ⟩ := dcp_nf U hU
  unfold vnorm
  congr 1
  simp only [happ, norm_mul, norm_w8, one_mul]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => rfl)

lemma neg_one_pow_succ (μ : ZMod 2) : (-1 : ℂ) ^ (μ + 1).val = -(-1 : ℂ) ^ μ.val := by
  rcases zmod2_cases μ with rfl | rfl
  · simp [show (1 : ZMod 2).val = 1 from rfl]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
    simp [show (1 : ZMod 2).val = 1 from rfl]

lemma proj_anti {n : ℕ} (g z : Mat n) (h : g * z = -(z * g)) (μ : ZMod 2) :
    g * pauliProj z μ = pauliProj z (μ + 1) * g := by
  simp only [pauliProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h, neg_one_pow_succ]
  rw [smul_neg, neg_smul]

lemma proj_comm {n : ℕ} (g z : Mat n) (h : g * z = z * g) (μ : ZMod 2) :
    g * pauliProj z μ = pauliProj z μ * g := by
  simp only [pauliProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h]

lemma Zs_mulVec_apply {n : ℕ} (v : Bits n) (χ : Bits n → ℂ) (y : Bits n) :
    (Zs v).mulVec χ y = (-1 : ℂ) ^ (dot v y).val * χ y := by
  rw [Zs, Matrix.mulVec_diagonal]

lemma signZ_proj {n : ℕ} (v : Bits n) (μ : ZMod 2) (φ : Bits n → ℂ) :
    (((-1 : ℂ) ^ μ.val) • Zs v).mulVec ((pauliProj (Zs v) μ).mulVec φ) =
      (pauliProj (Zs v) μ).mulVec φ := by
  funext y
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Zs_mulVec_apply, pauliProj_Z_apply]
  split_ifs with h
  · rw [h, ← mul_assoc, neg_one_pow_sq, one_mul]
  · ring

lemma proj_of_signZ {n : ℕ} (v : Bits n) (μ : ZMod 2) (φ : Bits n → ℂ)
    (h : (((-1 : ℂ) ^ μ.val) • Zs v).mulVec φ = φ) : (pauliProj (Zs v) μ).mulVec φ = φ := by
  funext y
  have hy := congrFun h y
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Zs_mulVec_apply] at hy
  rw [pauliProj_Z_apply]
  split_ifs with h1
  · rfl
  · have hz2 : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    have h2 : dot v y = μ + 1 := hz2 _ _ h1
    rw [h2, neg_one_pow_succ, ← mul_assoc, mul_neg, neg_one_pow_sq] at hy
    have : (2 : ℂ) * φ y = 0 := by linear_combination -hy
    have h0 : φ y = 0 := by simpa using this
    rw [h0]

lemma proj_proj_succ {n : ℕ} (v : Bits n) (μ : ZMod 2) (φ : Bits n → ℂ) :
    (pauliProj (Zs v) (μ + 1)).mulVec ((pauliProj (Zs v) μ).mulVec φ) = 0 := by
  funext y
  rw [pauliProj_Z_apply, pauliProj_Z_apply, Pi.zero_apply]
  split_ifs with h1 h2
  · rw [h2] at h1
    rcases zmod2_cases μ with h | h <;> simp [h] at h1
  · rfl
  · rfl

lemma Zs_mul_self {n : ℕ} (v : Bits n) : Zs v * Zs v = 1 := by
  rw [Zs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  exact neg_one_pow_sq _

lemma signZ_sq {n : ℕ} (v : Bits n) (μ : ZMod 2) :
    (((-1 : ℂ) ^ μ.val) • Zs v) * (((-1 : ℂ) ^ μ.val) • Zs v) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_one_pow_sq, one_smul, Zs_mul_self]

lemma isDCP_signZ {n : ℕ} (v : Bits n) (μ : ZMod 2) : IsDCP (((-1 : ℂ) ^ μ.val) • Zs v) := by
  rw [neg_one_pow_w8]
  exact isDCP_w8_smul _ (isDCP_Zs v)

lemma anti_inv {n : ℕ} (g : (Mat n)ˣ) (z : Mat n) (h : (g : Mat n) * z = -(z * g)) :
    ((g⁻¹ : (Mat n)ˣ) : Mat n) * z = -(z * ((g⁻¹ : (Mat n)ˣ) : Mat n)) := by
  have e1 : ((g⁻¹ : (Mat n)ˣ) : Mat n) * (g : Mat n) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have e2 : (g : Mat n) * ((g⁻¹ : (Mat n)ˣ) : Mat n) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hzg : z * (g : Mat n) = -((g : Mat n) * z) := by rw [h, neg_neg]
  calc ((g⁻¹ : (Mat n)ˣ) : Mat n) * z
      = ((g⁻¹ : (Mat n)ˣ) : Mat n) * z * ((g : Mat n) * ((g⁻¹ : (Mat n)ˣ) : Mat n)) := by
        rw [e2, Matrix.mul_one]
    _ = ((g⁻¹ : (Mat n)ˣ) : Mat n) * (z * (g : Mat n)) * ((g⁻¹ : (Mat n)ˣ) : Mat n) := by
        simp only [Matrix.mul_assoc]
    _ = ((g⁻¹ : (Mat n)ˣ) : Mat n) * (-((g : Mat n) * z)) * ((g⁻¹ : (Mat n)ˣ) : Mat n) := by
        rw [hzg]
    _ = -((((g⁻¹ : (Mat n)ˣ) : Mat n) * (g : Mat n)) * (z * ((g⁻¹ : (Mat n)ˣ) : Mat n))) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(z * ((g⁻¹ : (Mat n)ˣ) : Mat n)) := by rw [e1, Matrix.one_mul]

lemma comm_inv {n : ℕ} (g : (Mat n)ˣ) (z : Mat n) (h : (g : Mat n) * z = z * g) :
    ((g⁻¹ : (Mat n)ˣ) : Mat n) * z = z * ((g⁻¹ : (Mat n)ˣ) : Mat n) := by
  have e1 : ((g⁻¹ : (Mat n)ˣ) : Mat n) * (g : Mat n) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have e2 : (g : Mat n) * ((g⁻¹ : (Mat n)ˣ) : Mat n) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]; rfl
  calc ((g⁻¹ : (Mat n)ˣ) : Mat n) * z
      = ((g⁻¹ : (Mat n)ˣ) : Mat n) * z * ((g : Mat n) * ((g⁻¹ : (Mat n)ˣ) : Mat n)) := by
        rw [e2, Matrix.mul_one]
    _ = ((g⁻¹ : (Mat n)ˣ) : Mat n) * (z * (g : Mat n)) * ((g⁻¹ : (Mat n)ˣ) : Mat n) := by
        simp only [Matrix.mul_assoc]
    _ = ((g⁻¹ : (Mat n)ˣ) : Mat n) * ((g : Mat n) * z) * ((g⁻¹ : (Mat n)ˣ) : Mat n) := by
        rw [h]
    _ = (((g⁻¹ : (Mat n)ˣ) : Mat n) * (g : Mat n)) * (z * ((g⁻¹ : (Mat n)ˣ) : Mat n)) := by
        simp only [Matrix.mul_assoc]
    _ = z * ((g⁻¹ : (Mat n)ˣ) : Mat n) := by rw [e1, Matrix.one_mul]

lemma mul_cc {n : ℕ} (a b z : Mat n) (ha : a * z = z * a) (hb : b * z = z * b) :
    (a * b) * z = z * (a * b) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

lemma mul_aa {n : ℕ} (a b z : Mat n) (ha : a * z = -(z * a)) (hb : b * z = -(z * b)) :
    (a * b) * z = z * (a * b) := by
  rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc]

lemma mul_ac {n : ℕ} (a b z : Mat n) (ha : a * z = -(z * a)) (hb : b * z = z * b) :
    (a * b) * z = -(z * (a * b)) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.neg_mul, Matrix.mul_assoc]

lemma mul_ca {n : ℕ} (a b z : Mat n) (ha : a * z = z * a) (hb : b * z = -(z * b)) :
    (a * b) * z = -(z * (a * b)) := by
  rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

lemma zmod2_succ_succ (μ : ZMod 2) : μ + 1 + 1 = μ := by
  rw [add_assoc, zmod2_add_self, add_zero]

open Classical in
lemma partA1 {n : ℕ} (ψ : Bits n → ℂ) (hψu : IsUnitVec ψ) (G : Subgroup (Mat n)ˣ)
    (hGD : G ≤ DCPGroup n) (hFix : FixG G = Submodule.span ℂ {ψ}) (v : Bits n)
    (g₀ : (Mat n)ˣ) (hg₀ : g₀ ∈ G) (hanti : (g₀ : Mat n) * Zs v = -(Zs v * (g₀ : Mat n)))
    (μ : ZMod 2) :
    measProb (Zs v) μ ψ = 1 / 2 ∧
      IsDCPStabGroup (Subgroup.closure ({g | g ∈ G ∧ (g : Mat n) * Zs v = Zs v * (g : Mat n)} ∪
        {u : (Mat n)ˣ | (u : Mat n) = ((-1 : ℂ) ^ μ.val) • Zs v}))
        ((pauliProj (Zs v) μ).mulVec ψ) := by
  have hψfix : ∀ g ∈ G, (g : Mat n).mulVec ψ = ψ :=
    (mem_FixG G ψ).mp (hFix ▸ Submodule.mem_span_singleton_self ψ)
  have hdcpG : ∀ g ∈ G, IsDCP (g : Mat n) := fun g hg => ⟨g, hGD hg, rfl⟩
  have hshift : ∀ ν : ZMod 2, (pauliProj (Zs v) (ν + 1)).mulVec ψ =
      (g₀ : Mat n).mulVec ((pauliProj (Zs v) ν).mulVec ψ) := by
    intro ν
    rw [Matrix.mulVec_mulVec, proj_anti _ _ hanti ν, ← Matrix.mulVec_mulVec, hψfix g₀ hg₀]
  have hnorm_eq : ∀ ν : ZMod 2, vnorm ((pauliProj (Zs v) (ν + 1)).mulVec ψ) =
      vnorm ((pauliProj (Zs v) ν).mulVec ψ) := by
    intro ν
    rw [hshift, vnorm_dcp _ (hdcpG g₀ hg₀)]
  have hsum : vnorm ((pauliProj (Zs v) 0).mulVec ψ) ^ 2 +
      vnorm ((pauliProj (Zs v) 1).mulVec ψ) ^ 2 = 1 := by
    have h1 : vnorm ψ = 1 := hψu
    have h2 : (∑ x, ‖ψ x‖ ^ 2) = 1 := by
      have := congrArg (· ^ 2) h1
      simp only [vnorm] at this
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), one_pow] at this
    unfold vnorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), ← Finset.sum_add_distrib, ← h2]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pauliProj_Z_apply, pauliProj_Z_apply]
    rcases zmod2_cases (dot v y) with h | h <;> simp [h]
  have hprob : measProb (Zs v) μ ψ = 1 / 2 := by
    unfold measProb
    have e := hnorm_eq 0
    rw [zero_add] at e
    rcases zmod2_cases μ with rfl | rfl
    · rw [e] at hsum
      linarith
    · rw [e] at hsum ⊢
      linarith
  refine ⟨hprob, ?_, ?_⟩
  · rw [Subgroup.closure_le]
    rintro u (⟨hu, _⟩ | hu)
    · exact hGD hu
    · obtain ⟨u', hu', hu'eq⟩ := isDCP_signZ v μ
      have : u = u' := Units.ext (by rw [hu'eq]; exact hu)
      rw [this]
      exact hu'
  · ext φ
    rw [fix_closure]
    constructor
    · intro hφ
      have hMM := signZ_sq v μ
      have hφμ : (pauliProj (Zs v) μ).mulVec φ = φ :=
        proj_of_signZ v μ φ (hφ ⟨_, _, hMM, hMM⟩ (Or.inr rfl))
      have hC : ∀ k ∈ G, (k : Mat n) * Zs v = Zs v * k → (k : Mat n).mulVec φ = φ :=
        fun k hk hkc => hφ k (Or.inl ⟨hk, hkc⟩)
      set χ := φ + (g₀ : Mat n).mulVec φ with hχ
      have hχC : ∀ k ∈ G, (k : Mat n) * Zs v = Zs v * k → (k : Mat n).mulVec χ = χ := by
        intro k hk hkc
        have hconj : ((g₀⁻¹ * k * g₀ : (Mat n)ˣ) : Mat n) * Zs v =
            Zs v * ((g₀⁻¹ * k * g₀ : (Mat n)ˣ) : Mat n) := by
          rw [Units.val_mul, Units.val_mul]
          exact mul_aa _ _ _ (mul_ac _ _ _ (anti_inv g₀ _ hanti) hkc) hanti
        have hmem : g₀⁻¹ * k * g₀ ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hg₀) hk) hg₀
        have h1 := hC _ hmem hconj
        have e : (k : Mat n) * (g₀ : Mat n) = (g₀ : Mat n) * ((g₀⁻¹ * k * g₀ : (Mat n)ˣ) : Mat n) := by
          rw [← Units.val_mul, ← Units.val_mul]
          congr 1
          group
        have h2 : (k : Mat n).mulVec ((g₀ : Mat n).mulVec φ) = (g₀ : Mat n).mulVec φ := by
          rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, h1]
        rw [hχ, Matrix.mulVec_add, hC k hk hkc, h2]
      have hχg₀ : (g₀ : Mat n).mulVec χ = χ := by
        have hsq : ((g₀ * g₀ : (Mat n)ˣ) : Mat n) * Zs v = Zs v * ((g₀ * g₀ : (Mat n)ˣ) : Mat n) := by
          rw [Units.val_mul]
          exact mul_aa _ _ _ hanti hanti
        have h1 := hC _ (G.mul_mem hg₀ hg₀) hsq
        rw [Units.val_mul, ← Matrix.mulVec_mulVec] at h1
        rw [hχ, Matrix.mulVec_add, h1, add_comm]
      have hχG : χ ∈ FixG G := by
        rw [mem_FixG]
        intro g hg
        rcases lemma_6 (g : Mat n) (hdcpG g hg) v with hc | ha
        · exact hχC g hg hc
        · have hk : ((g₀⁻¹ * g : (Mat n)ˣ) : Mat n) * Zs v = Zs v * ((g₀⁻¹ * g : (Mat n)ˣ) : Mat n) := by
            rw [Units.val_mul]
            exact mul_aa _ _ _ (anti_inv g₀ _ hanti) ha
          have e : g = g₀ * (g₀⁻¹ * g) := by group
          rw [e, Units.val_mul, ← Matrix.mulVec_mulVec,
            hχC _ (G.mul_mem (G.inv_mem hg₀) hg) hk, hχg₀]
      rw [hFix] at hχG
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hχG
      have hrel : (g₀ : Mat n) * pauliProj (Zs v) (μ + 1) = pauliProj (Zs v) μ * (g₀ : Mat n) := by
        rw [proj_anti _ _ hanti (μ + 1), zmod2_succ_succ]
      have hPχ : (pauliProj (Zs v) μ).mulVec χ = φ := by
        rw [hχ, Matrix.mulVec_add, hφμ, Matrix.mulVec_mulVec, ← hrel, ← Matrix.mulVec_mulVec,
          ← hφμ, proj_proj_succ, Matrix.mulVec_zero, add_zero]
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      rw [← hPχ, ← hc, Matrix.mulVec_smul]
    · intro hφ u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
      rw [Matrix.mulVec_smul]
      congr 1
      rcases hu with ⟨hu, huc⟩ | hu
      · rw [Matrix.mulVec_mulVec, proj_comm _ _ huc μ, ← Matrix.mulVec_mulVec, hψfix u hu]
      · rw [hu]
        exact signZ_proj v μ ψ

open Classical in
lemma partB {n : ℕ} (ψ : Bits n → ℂ) (hψu : IsUnitVec ψ) (G : Subgroup (Mat n)ˣ)
    (hGD : G ≤ DCPGroup n) (hFix : FixG G = Submodule.span ℂ {ψ}) (v : Bits n)
    (hall : ∀ g ∈ G, (g : Mat n) * Zs v = Zs v * (g : Mat n)) :
    ∃ μ : ZMod 2, (∃ u ∈ Dstab ψ, (u : Mat n) = ((-1 : ℂ) ^ μ.val) • Zs v) ∧
      (∀ μ' : ZMod 2, (∃ u ∈ Dstab ψ, (u : Mat n) = ((-1 : ℂ) ^ μ'.val) • Zs v) → μ' = μ) ∧
      measProb (Zs v) μ ψ = 1 ∧ (pauliProj (Zs v) μ).mulVec ψ = ψ ∧
      (pauliProj (Zs v) (μ + 1)).mulVec ψ = 0 ∧ IsDCPStabGroup G ψ := by
  have hψ0 : ψ ≠ 0 := by
    intro h
    have := hψu
    rw [IsUnitVec, h] at this
    simp [vnorm] at this
  have hzψ : (Zs v).mulVec ψ ∈ FixG G := by
    rw [mem_FixG]
    intro g hg
    have hψfix : (g : Mat n).mulVec ψ = ψ :=
      (mem_FixG G ψ).mp (hFix ▸ Submodule.mem_span_singleton_self ψ) g hg
    rw [Matrix.mulVec_mulVec, hall g hg, ← Matrix.mulVec_mulVec, hψfix]
  rw [hFix] at hzψ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzψ
  have hc2 : c * c = 1 := by
    have h1 : (Zs v).mulVec ((Zs v).mulVec ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, Zs_mul_self, Matrix.one_mulVec]
    rw [← hc, Matrix.mulVec_smul, ← hc, smul_smul] at h1
    obtain ⟨y, hy⟩ := exists_ne_of_ne_zero hψ0
    have := congrFun h1 y
    rw [Pi.smul_apply, smul_eq_mul] at this
    have h3 : (c * c - 1) * ψ y = 0 := by linear_combination this
    rcases mul_eq_zero.mp h3 with h | h
    · linear_combination h
    · exact absurd h hy
  obtain ⟨μ, hμ⟩ : ∃ μ : ZMod 2, c = (-1 : ℂ) ^ μ.val := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h | h
    · exact ⟨0, by simp; linear_combination h⟩
    · exact ⟨1, by rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]; linear_combination h⟩
  have hzψ' : (Zs v).mulVec ψ = ((-1 : ℂ) ^ μ.val) • ψ := by rw [← hc, hμ]
  have hfixM : (((-1 : ℂ) ^ μ.val) • Zs v).mulVec ψ = ψ := by
    rw [Matrix.smul_mulVec, hzψ', smul_smul, neg_one_pow_sq, one_smul]
  have hP : ∀ ν : ZMod 2, (pauliProj (Zs v) ν).mulVec ψ =
      ((1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ ν.val * (-1 : ℂ) ^ μ.val)) • ψ := by
    intro ν
    rw [pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hzψ', smul_smul]
    funext y
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_, ⟨hGD, hFix⟩⟩
  · obtain ⟨u, hu, hueq⟩ := isDCP_signZ v μ
    refine ⟨u, Subgroup.mem_inf.mpr ⟨hu, fun w hw => ?_⟩, hueq⟩
    rw [Set.mem_singleton_iff] at hw
    rw [hw, hueq]
    exact hfixM
  · rintro μ' ⟨u, hu, hueq⟩
    have h1 : (u : Mat n).mulVec ψ = ψ := (Subgroup.mem_inf.mp hu).2 ψ (Set.mem_singleton ψ)
    rw [hueq, Matrix.smul_mulVec, hzψ', smul_smul] at h1
    obtain ⟨y, hy⟩ := exists_ne_of_ne_zero hψ0
    have h2 := congrFun h1 y
    rw [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : ((-1 : ℂ) ^ μ'.val * (-1 : ℂ) ^ μ.val - 1) * ψ y = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · have h4 : (-1 : ℂ) ^ μ'.val = (-1 : ℂ) ^ μ.val := by
        have := neg_one_pow_sq μ
        linear_combination (-1 : ℂ) ^ μ.val * h - (-1 : ℂ) ^ μ'.val * this
      rcases zmod2_cases μ with h5 | h5 <;> rcases zmod2_cases μ' with h6 | h6 <;>
        simp [h5, h6, show (1 : ZMod 2).val = 1 from rfl] at h4 ⊢ <;> norm_num at h4
    · exact absurd h hy
  · unfold measProb
    rw [hP μ, neg_one_pow_sq, show (1 / 2 : ℂ) * (1 + 1) = 1 by norm_num, one_smul]
    rw [show vnorm ψ = 1 from hψu, one_pow]
  · rw [hP μ, neg_one_pow_sq, show (1 / 2 : ℂ) * (1 + 1) = 1 by norm_num, one_smul]
  · rw [hP (μ + 1), neg_one_pow_succ]
    rw [show (1 / 2 : ℂ) * (1 + -(-1 : ℂ) ^ μ.val * (-1 : ℂ) ^ μ.val) = 0 by
      rw [neg_mul, neg_one_pow_sq]; ring, zero_smul]


/-! ### The generator rule -/

lemma diag_mul_Zs {n : ℕ} (A : Mat n) (hA : A.IsDiag) (v : Bits n) : A * Zs v = Zs v * A := by
  rw [← hA.diagonal_diag, Zs, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  ring

lemma isDiag_of_DiagUnits {n : ℕ} (u : (Mat n)ˣ) (hu : u ∈ DiagUnits n) : (u : Mat n).IsDiag := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact Matrix.isDiag_one
  | mul x y _ _ hx hy =>
      rw [Units.val_mul, ← hx.diagonal_diag, ← hy.diagonal_diag, Matrix.diagonal_mul_diagonal]
      exact Matrix.isDiag_diagonal _
  | inv x _ hx =>
      set d := Matrix.diag (x : Mat n) with hd
      have hxd : (x : Mat n) = Matrix.diagonal d := hx.diagonal_diag.symm
      have hdne : ∀ i, d i ≠ 0 := by
        intro i h0
        have h1 : ((x⁻¹ : (Mat n)ˣ) : Mat n) * (x : Mat n) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel]; rfl
        have h2 := congrFun (congrFun h1 i) i
        rw [Matrix.mul_apply, hxd, Matrix.one_apply_eq] at h2
        simp only [Matrix.diagonal_apply] at h2
        rw [Finset.sum_eq_single i] at h2
        · rw [if_pos rfl, h0, mul_zero] at h2
          exact zero_ne_one h2
        · intro b _ hb
          rw [if_neg hb, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hinv : ((x⁻¹ : (Mat n)ˣ) : Mat n) = Matrix.diagonal (fun i => (d i)⁻¹) := by
        have h1 : ((x⁻¹ : (Mat n)ˣ) : Mat n) * (x : Mat n) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel]; rfl
        calc ((x⁻¹ : (Mat n)ˣ) : Mat n)
            = ((x⁻¹ : (Mat n)ˣ) : Mat n) * ((x : Mat n) * Matrix.diagonal (fun i => (d i)⁻¹)) := by
              rw [hxd, Matrix.diagonal_mul_diagonal]
              rw [show (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℂ) from funext fun i =>
                mul_inv_cancel₀ (hdne i), Matrix.diagonal_one, Matrix.mul_one]
          _ = Matrix.diagonal (fun i => (d i)⁻¹) := by
              rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [hinv]
      exact Matrix.isDiag_diagonal _

lemma pi_one_G {n : ℕ} : piX ((1 : (Mat n)ˣ) : Mat n) = 0 := by
  have hdcp : IsDCP ((1 : (Mat n)ˣ) : Mat n) := ⟨1, (DCPGroup n).one_mem, rfl⟩
  have h := piX_mul ((1 : (Mat n)ˣ) : Mat n) ((1 : (Mat n)ˣ) : Mat n) hdcp hdcp
    (by rw [← Units.val_mul, mul_one]; exact hdcp)
  rw [← Units.val_mul, mul_one] at h
  have h2 : piX ((1 : (Mat n)ˣ) : Mat n) + piX ((1 : (Mat n)ˣ) : Mat n) =
      piX ((1 : (Mat n)ˣ) : Mat n) + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

lemma pi_mul_D {n : ℕ} (g h : (Mat n)ˣ) (hg : g ∈ DCPGroup n) (hh : h ∈ DCPGroup n) :
    piX ((g * h : (Mat n)ˣ) : Mat n) = piX (g : Mat n) + piX (h : Mat n) := by
  rw [Units.val_mul]
  exact piX_mul _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    (by rw [← Units.val_mul]; exact ⟨g * h, (DCPGroup n).mul_mem hg hh, rfl⟩)

lemma pi_inv_D {n : ℕ} (g : (Mat n)ˣ) (hg : g ∈ DCPGroup n) :
    piX ((g⁻¹ : (Mat n)ˣ) : Mat n) = piX (g : Mat n) := by
  have h := pi_mul_D g g⁻¹ hg ((DCPGroup n).inv_mem hg)
  rw [mul_inv_cancel, pi_one_G] at h
  calc piX ((g⁻¹ : (Mat n)ˣ) : Mat n)
      = piX ((g⁻¹ : (Mat n)ˣ) : Mat n) + (piX (g : Mat n) + piX (g : Mat n)) := by
        rw [add_self_bits, add_zero]
    _ = (piX (g : Mat n) + piX ((g⁻¹ : (Mat n)ˣ) : Mat n)) + piX (g : Mat n) := by abel
    _ = piX (g : Mat n) := by rw [← h, zero_add]

lemma delta_of_pi_zero {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) (g : (Mat n)ˣ)
    (hg : g ∈ G) (hpi : piX (g : Mat n) = 0) : g ∈ DeltaG G := by
  refine Subgroup.mem_inf.mpr ⟨hg, Subgroup.subset_closure ?_⟩
  obtain ⟨k, s, M, hM, hgnf⟩ := piX_spec (g : Mat n) ⟨g, hGD hg, rfl⟩
  rw [hpi] at hgnf
  show (g : Mat n).IsDiag
  rw [hgnf, nfOp, Xs_zero, Matrix.mul_one, ← diag_eq_dsm s M hM, Matrix.smul_eq_diagonal_mul]
  rw [Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

lemma comm_and_anti {n : ℕ} (g : (Mat n)ˣ) (v : Bits n) (hc : (g : Mat n) * Zs v = Zs v * g)
    (ha : (g : Mat n) * Zs v = -(Zs v * g)) : False := by
  have h0 : Zs v * (g : Mat n) = 0 := by
    have : (2 : ℂ) • (Zs v * (g : Mat n)) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have h1 : (Zs v * (g : Mat n)) * (((g⁻¹ : (Mat n)ˣ) : Mat n) * Zs v) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g : Mat n), ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul, Zs_mul_self]
  rw [h0, Matrix.zero_mul] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this


open Classical in
lemma gen_rule {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) (v : Bits n)
    {m r : ℕ} (δ : Fin m → (Mat n)ˣ) (h : Fin r → (Mat n)ˣ) (j : Fin r)
    (hδ : Subgroup.closure (Set.range δ) = DeltaG G) (hh : ∀ i, h i ∈ G)
    (hspan : Submodule.span (ZMod 2) (Set.range fun i => piX (h i : Mat n)) = XG G)
    (hj : (h j : Mat n) * Zs v = -(Zs v * (h j : Mat n))) :
    Subgroup.closure {g | g ∈ G ∧ (g : Mat n) * Zs v = Zs v * (g : Mat n)} =
      Subgroup.closure (Set.range δ ∪
        {u | ∃ i, (h i : Mat n) * Zs v = Zs v * (h i : Mat n) ∧ u = h i} ∪
        {u | ∃ i, i ≠ j ∧ (h i : Mat n) * Zs v = -(Zs v * (h i : Mat n)) ∧ u = h i * h j}) := by
  set K := Subgroup.closure (Set.range δ ∪
    {u | ∃ i, (h i : Mat n) * Zs v = Zs v * (h i : Mat n) ∧ u = h i} ∪
    {u | ∃ i, i ≠ j ∧ (h i : Mat n) * Zs v = -(Zs v * (h i : Mat n)) ∧ u = h i * h j}) with hK
  have hδK : DeltaG G ≤ K := by
    rw [← hδ]
    exact Subgroup.closure_mono (fun x hx => Or.inl (Or.inl hx))
  have hdelta : ∀ g ∈ G, piX (g : Mat n) = 0 → g ∈ K :=
    fun g hg hpi => hδK (delta_of_pi_zero G hGD g hg hpi)
  have hcommK : ∀ a ∈ G, ∀ b ∈ G, a * b * a⁻¹ * b⁻¹ ∈ K := by
    intro a ha b hb
    have hm1 := G.mul_mem ha hb
    have hm2 := G.mul_mem hm1 (G.inv_mem ha)
    apply hdelta _ (G.mul_mem hm2 (G.inv_mem hb))
    rw [pi_mul_D _ _ (hGD hm2) (hGD (G.inv_mem hb)), pi_mul_D _ _ (hGD hm1) (hGD (G.inv_mem ha)),
      pi_mul_D _ _ (hGD ha) (hGD hb), pi_inv_D _ (hGD ha), pi_inv_D _ (hGD hb)]
    rw [show piX (a : Mat n) + piX (b : Mat n) + piX (a : Mat n) + piX (b : Mat n) =
      (piX (a : Mat n) + piX (a : Mat n)) + (piX (b : Mat n) + piX (b : Mat n)) by abel,
      add_self_bits, add_self_bits, add_zero]
  have hsqK : ∀ a ∈ G, a * a ∈ K := by
    intro a ha
    apply hdelta _ (G.mul_mem ha ha)
    rw [pi_mul_D _ _ (hGD ha) (hGD ha), add_self_bits]
  have hKc : ∀ k ∈ K, (k : Mat n) * Zs v = Zs v * (k : Mat n) := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
        rcases hx with (⟨a, rfl⟩ | ⟨i, hic, rfl⟩) | ⟨i, _, hia, rfl⟩
        · have hd : δ a ∈ DeltaG G := hδ ▸ Subgroup.subset_closure ⟨a, rfl⟩
          exact diag_mul_Zs _ (isDiag_of_DiagUnits _ (Subgroup.mem_inf.mp hd).2) v
        · exact hic
        · rw [Units.val_mul]
          exact mul_aa _ _ _ hia hj
    | one => simp
    | mul x y _ _ hx hy =>
        rw [Units.val_mul]
        exact mul_cc _ _ _ hx hy
    | inv x _ hx => exact comm_inv x _ hx
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g ⟨hgG, hgc⟩
    have hpig : piX (g : Mat n) ∈ XG G := Submodule.subset_span ⟨g, hgG, rfl⟩
    rw [← hspan] at hpig
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hpig
    set f : Fin r → (Mat n)ˣ := fun i => if a i = 1 then h i else 1 with hf
    have hfG : ∀ i, f i ∈ G := by
      intro i
      simp only [hf]
      split_ifs
      · exact hh i
      · exact G.one_mem
    have hpif : ∀ i, piX (f i : Mat n) = a i • piX (h i : Mat n) := by
      intro i
      simp only [hf]
      split_ifs with hai
      · rw [hai, one_smul]
      · have : a i = 0 := by
          rcases zmod2_cases (a i) with h0 | h0
          · exact h0
          · exact absurd h0 hai
        rw [this, zero_smul, pi_one_G]
    have hclaim : ∀ l : List (Fin r), (l.map f).prod ∈ G ∧
        piX (((l.map f).prod : (Mat n)ˣ) : Mat n) = (l.map (fun i => a i • piX (h i : Mat n))).sum ∧
        ((l.map f).prod ∈ K ∨ (l.map f).prod * (h j)⁻¹ ∈ K) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
          simp only [List.map_nil, List.prod_nil, List.sum_nil]
          exact ⟨G.one_mem, pi_one_G, Or.inl K.one_mem⟩
      | append_singleton l i ih =>
          obtain ⟨hPG, hPpi, hPK⟩ := ih
          simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, List.sum_append, List.sum_cons, List.sum_nil,
            add_zero]
          set P := (l.map f).prod with hP
          refine ⟨G.mul_mem hPG (hfG i), ?_, ?_⟩
          · rw [pi_mul_D _ _ (hGD hPG) (hGD (hfG i)), hPpi, hpif]
          · by_cases hai : a i = 1
            · have hfi : f i = h i := by simp only [hf]; rw [if_pos hai]
              rw [hfi]
              by_cases hij : i = j
              · subst hij
                rcases hPK with hP1 | hP1
                · right
                  rw [mul_inv_cancel_right]
                  exact hP1
                · left
                  have e : P * h i = (P * (h i)⁻¹) * (h i * h i) := by group
                  rw [e]
                  exact K.mul_mem hP1 (hsqK _ (hh i))
              · rcases lemma_6 (h i : Mat n) ⟨h i, hGD (hh i), rfl⟩ v with hic | hia
                · have hiK : h i ∈ K := Subgroup.subset_closure (Or.inl (Or.inr ⟨i, hic, rfl⟩))
                  rcases hPK with hP1 | hP1
                  · left
                    exact K.mul_mem hP1 hiK
                  · right
                    have e : P * h i * (h j)⁻¹ =
                        (P * (h j)⁻¹) * (h j * h i * (h j)⁻¹ * (h i)⁻¹) * h i := by group
                    rw [e]
                    exact K.mul_mem (K.mul_mem hP1 (hcommK _ (hh j) _ (hh i))) hiK
                · have hpK : h i * h j ∈ K := Subgroup.subset_closure (Or.inr ⟨i, hij, hia, rfl⟩)
                  rcases hPK with hP1 | hP1
                  · right
                    have e : P * h i * (h j)⁻¹ = P * (h i * h j) * (h j * h j)⁻¹ := by group
                    rw [e]
                    exact K.mul_mem (K.mul_mem hP1 hpK) (K.inv_mem (hsqK _ (hh j)))
                  · left
                    have e : P * h i =
                        (P * (h j)⁻¹) * (h j * h i * (h j)⁻¹ * (h i)⁻¹) * (h i * h j) := by group
                    rw [e]
                    exact K.mul_mem (K.mul_mem hP1 (hcommK _ (hh j) _ (hh i))) hpK
            · have hfi : f i = 1 := by simp only [hf]; rw [if_neg hai]
              rw [hfi, mul_one]
              exact hPK
    obtain ⟨hg'G, hg'pi, hg'K⟩ := hclaim (List.finRange r)
    set g' := ((List.finRange r).map f).prod with hg'
    have hpi' : piX (g' : Mat n) = piX (g : Mat n) := by
      rw [hg'pi, ← ha, Fin.sum_univ_def]
    have hgg' : g * g'⁻¹ ∈ K := by
      apply hdelta _ (G.mul_mem hgG (G.inv_mem hg'G))
      rw [pi_mul_D _ _ (hGD hgG) (hGD (G.inv_mem hg'G)), pi_inv_D _ (hGD hg'G), hpi',
        add_self_bits]
    have hg_eq : g = (g * g'⁻¹) * g' := by group
    rcases hg'K with h1 | h1
    · rw [hg_eq]
      exact K.mul_mem hgg' h1
    · exfalso
      have hgc' : (g' : Mat n) * Zs v = Zs v * (g' : Mat n) := by
        have e : g' = (g * g'⁻¹)⁻¹ * g := by group
        rw [e, Units.val_mul]
        exact mul_cc _ _ _ (comm_inv _ _ (hKc _ hgg')) hgc
      have hjc : (h j : Mat n) * Zs v = Zs v * (h j : Mat n) := by
        have e : h j = (g' * (h j)⁻¹)⁻¹ * g' := by group
        rw [e, Units.val_mul]
        exact mul_cc _ _ _ (comm_inv _ _ (hKc _ h1)) hgc'
      exact comm_and_anti (h j) v hjc hj
  · rw [Subgroup.closure_le]
    rintro u ((⟨a, rfl⟩ | ⟨i, hic, rfl⟩) | ⟨i, _, hia, rfl⟩)
    · have hd : δ a ∈ DeltaG G := hδ ▸ Subgroup.subset_closure ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨(Subgroup.mem_inf.mp hd).1,
        diag_mul_Zs _ (isDiag_of_DiagUnits _ (Subgroup.mem_inf.mp hd).2) v⟩
    · exact Subgroup.subset_closure ⟨hh i, hic⟩
    · exact Subgroup.subset_closure ⟨G.mul_mem (hh i) (hh j), by
        rw [Units.val_mul]; exact mul_aa _ _ _ hia hj⟩


end P2M_prop10

namespace P2M_H

variable {m d : ℕ} [NeZero m]

/-- Divisibility of a coordinate of an element of the span of rows with pivot `≥ j`. -/
lemma coord_dvd (H : List ((Fin d → ZMod m) × Fin d)) (hlead : ∀ p ∈ H, ∀ j, j < p.2 → p.1 j = 0)
    (j : Fin d) (q : ℕ) (hq : q ∣ m) (hrow : ∀ p ∈ H, p.2 = j → q ∣ (p.1 j).val)
    (v : Fin d → ZMod m) (hv : v ∈ Submodule.span (ZMod m) {h | ∃ p ∈ H, j ≤ p.2 ∧ p.1 = h}) :
    q ∣ (v j).val := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, hj, rfl⟩ := hx
    rcases lt_or_eq_of_le hj with h | h
    · rw [hlead p hp j h, ZMod.val_zero]; exact dvd_zero q
    · exact hrow p hp h.symm
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Pi.add_apply, ZMod.val_add]
    exact (Nat.dvd_mod_iff hq).mpr (dvd_add hx hy)
  | smul c x _ hx =>
    rw [Pi.smul_apply, smul_eq_mul, ZMod.val_mul]
    exact (Nat.dvd_mod_iff hq).mpr (dvd_mul_of_dvd_right hx _)

lemma val_eq_of_dvd_sub (p a b : ZMod m) (hp : p.val ∣ m) (hap : a.val < p.val) (hbp : b.val < p.val)
    (h : p.val ∣ (a - b).val) : a = b := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  apply ZMod.val_injective
  -- (a - b).val ≡ a.val - b.val (mod m)
  have h1 : ((a - b).val : ℤ) ≡ (a.val : ℤ) - b.val [ZMOD m] := by
    have := ZMod.val_intCast (n := m) ((a.val : ℤ) - b.val)
    rw [Int.ModEq]
    have e : ((((a.val : ℤ) - b.val) : ℤ) : ZMod m) = a - b := by push_cast; simp
    rw [← e]
    rw [ZMod.val_intCast]
    exact Int.emod_emod_of_dvd _ (dvd_refl _)
  have h2 : (p.val : ℤ) ∣ (a.val : ℤ) - b.val := by
    have hpm : (p.val : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hp
    have h3 : (p.val : ℤ) ∣ ((a - b).val : ℤ) := Int.natCast_dvd_natCast.mpr h
    have h4 := (Int.ModEq.dvd h1.symm)
    -- m ∣ (a - b).val - (a.val - b.val)
    have h5 : (p.val : ℤ) ∣ ((a - b).val : ℤ) - ((a.val : ℤ) - b.val) := by
      have := dvd_trans hpm (Int.ModEq.dvd h1.symm)
      simpa using this
    have := dvd_sub h3 h5
    simpa using this
  obtain ⟨k, hk⟩ := h2
  have hk0 : k = 0 := by
    by_contra hk0
    have : (p.val : ℤ) ≤ |(a.val : ℤ) - b.val| := by
      rw [hk, abs_mul]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have hpv : (0 : ℤ) ≤ (p.val : ℤ) := by positivity
      rw [abs_of_nonneg hpv]
      nlinarith
    have h6 : |(a.val : ℤ) - b.val| < p.val := by
      rw [abs_lt]; constructor <;> omega
    omega
  rw [hk0, mul_zero] at hk
  omega

lemma col_unique {α : Type*} (H : List (α × Fin d)) (hord : H.Pairwise (fun p p' => p.2 < p'.2)) :
    ∀ p ∈ H, ∀ p' ∈ H, p.2 = p'.2 → p = p' := by
  induction H with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hord
    intro p hp p' hp' h
    rcases List.mem_cons.mp hp with h1 | h1 <;> rcases List.mem_cons.mp hp' with h2 | h2
    · rw [h1, h2]
    · rw [h1] at h; exact absurd h (ne_of_lt (hord.1 p' h2))
    · rw [h2] at h; exact absurd h.symm (ne_of_lt (hord.1 p h1))
    · exact ih hord.2 p h1 p' h2 h

lemma pair_rel {α : Type*} (H : List (α × Fin d)) (R : α × Fin d → α × Fin d → Prop)
    (hord : H.Pairwise (fun p p' => p.2 < p'.2)) (hR : H.Pairwise R) :
    ∀ p ∈ H, ∀ p' ∈ H, p.2 < p'.2 → R p p' := by
  induction H with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hord hR
    intro p hp p' hp' h
    rcases List.mem_cons.mp hp with h1 | h1 <;> rcases List.mem_cons.mp hp' with h2 | h2
    · rw [h1, h2] at h; exact absurd h (lt_irrefl _)
    · rw [h1]; exact hR.1 p' h2
    · rw [h2] at h; exact absurd (h.trans (hord.1 p h1)) (lt_irrefl _)
    · exact ih hord.2 hR.2 p h1 p' h2 h

lemma row_mem (N : Submodule (ZMod m) (Fin d → ZMod m)) (H : List ((Fin d → ZMod m) × Fin d))
    (hH : IsHowellNF N H) : ∀ p ∈ H, p.1 ∈ N := by
  intro p hp
  rw [← hH.1]
  exact Submodule.subset_span ⟨p, hp, rfl⟩

lemma rem_unique (N : Submodule (ZMod m) (Fin d → ZMod m)) (H : List ((Fin d → ZMod m) × Fin d))
    (hH : IsHowellNF N H) (a b : Fin d → ZMod m) (c : ℕ) (hab : a - b ∈ N)
    (hz : ∀ j : Fin d, j.val < c → a j = b j)
    (hra : ∀ p ∈ H, c ≤ p.2.val → (a p.2).val < (p.1 p.2).val)
    (hrb : ∀ p ∈ H, c ≤ p.2.val → (b p.2).val < (p.1 p.2).val) : a = b := by
  obtain ⟨_, hlead, hord, hdvd, _, h4⟩ := hH
  have key : ∀ k : ℕ, ∀ j : Fin d, j.val < k → a j = b j := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact ih j h
      · by_cases hjc : j.val < c
        · exact hz j hjc
        · push Not at hjc
          have hmem : a - b ∈ Submodule.span (ZMod m) {h | ∃ p ∈ H, j ≤ p.2 ∧ p.1 = h} :=
            (h4 j (a - b)).mp ⟨hab, fun j' hj' => by
              rw [Pi.sub_apply, ih j' (by rw [← h]; exact hj'), sub_self]⟩
          by_cases hrow : ∃ p ∈ H, p.2 = j
          · obtain ⟨p, hp, hpj⟩ := hrow
            have hdv := coord_dvd H (fun p hp => (hlead p hp).2) j (p.1 p.2).val (hdvd p hp)
              (fun q hq hqj => by
                rw [col_unique H hord q hq p hp (hqj.trans hpj.symm), hpj]) (a - b) hmem
            subst hpj
            exact val_eq_of_dvd_sub (p.1 p.2) (a p.2) (b p.2) (hdvd p hp) (hra p hp hjc)
              (hrb p hp hjc) hdv
          · have hdv := coord_dvd H (fun p hp => (hlead p hp).2) j m (dvd_refl m)
              (fun p hp hpj => absurd ⟨p, hp, hpj⟩ hrow) (a - b) hmem
            have h0 : (a - b) j = 0 :=
              (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdv (ZMod.val_lt _))
            rw [Pi.sub_apply, sub_eq_zero] at h0
            exact h0
  funext j
  exact key (j.val + 1) j (Nat.lt_succ_self _)

lemma howell_unique (N : Submodule (ZMod m) (Fin d → ZMod m)) (H H' : List ((Fin d → ZMod m) × Fin d))
    (hH : IsHowellNF N H) (hH' : IsHowellNF N H') : H = H' := by
  have hrowH := row_mem N H hH
  have hrowH' := row_mem N H' hH'
  have col_ex : ∀ (H₁ H₂ : List ((Fin d → ZMod m) × Fin d)), IsHowellNF N H₁ → IsHowellNF N H₂ →
      ∀ p ∈ H₁, ∃ q ∈ H₂, q.2 = p.2 := by
    intro H₁ H₂ h₁ h₂ p hp
    by_contra hno
    push Not at hno
    have hmem : p.1 ∈ Submodule.span (ZMod m) {h | ∃ q ∈ H₂, p.2 ≤ q.2 ∧ q.1 = h} :=
      (h₂.2.2.2.2.2 p.2 p.1).mp ⟨row_mem N H₁ h₁ p hp, (h₁.2.1 p hp).2⟩
    have hdv := coord_dvd H₂ (fun p hp => (h₂.2.1 p hp).2) p.2 m (dvd_refl m)
      (fun q hq hqj => absurd hqj (hno q hq)) p.1 hmem
    have h0 : p.1 p.2 = 0 := (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdv (ZMod.val_lt _))
    exact (h₁.2.1 p hp).1 h0
  have piv_dvd : ∀ (H₁ H₂ : List ((Fin d → ZMod m) × Fin d)), IsHowellNF N H₁ → IsHowellNF N H₂ →
      ∀ p ∈ H₁, ∀ q ∈ H₂, p.2 = q.2 → (q.1 q.2).val ∣ (p.1 p.2).val := by
    intro H₁ H₂ h₁ h₂ p hp q hq hpq
    have hmem : p.1 ∈ Submodule.span (ZMod m) {h | ∃ r ∈ H₂, p.2 ≤ r.2 ∧ r.1 = h} :=
      (h₂.2.2.2.2.2 p.2 p.1).mp ⟨row_mem N H₁ h₁ p hp, (h₁.2.1 p hp).2⟩
    have hdv := coord_dvd H₂ (fun p hp => (h₂.2.1 p hp).2) p.2 (q.1 q.2).val (h₂.2.2.2.1 q hq)
      (fun r hr hrj => by
        rw [col_unique H₂ h₂.2.2.1 r hr q hq (hrj.trans hpq), ← hpq]) p.1 hmem
    exact hdv
  have piv_eq : ∀ p ∈ H, ∀ q ∈ H', p.2 = q.2 → p.1 p.2 = q.1 q.2 := by
    intro p hp q hq hpq
    apply ZMod.val_injective
    exact Nat.dvd_antisymm (piv_dvd H' H hH' hH q hq p hp hpq.symm) (piv_dvd H H' hH hH' p hp q hq hpq)
  have row_eq : ∀ p ∈ H, ∀ q ∈ H', p.2 = q.2 → p.1 = q.1 := by
    intro p hp q hq hpq
    apply rem_unique N H hH p.1 q.1 (p.2.val + 1) (N.sub_mem (hrowH p hp) (hrowH' q hq))
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · rw [(hH.2.1 p hp).2 j h, (hH'.2.1 q hq).2 j (by rw [← hpq]; exact h)]
      · have hj' : j = p.2 := Fin.ext h
        subst hj'
        rw [piv_eq p hp q hq hpq, hpq]
    · intro r hr hc
      exact pair_rel H _ hH.2.2.1 hH.2.2.2.2.1 p hp r hr (by
        show p.2.val < r.2.val; omega)
    · intro r hr hc
      obtain ⟨t, ht, hcol⟩ := col_ex H H' hH hH' r hr
      have hpv : r.1 r.2 = t.1 t.2 := piv_eq r hr t ht hcol.symm
      rw [hpv, ← hcol]
      exact pair_rel H' _ hH'.2.2.1 hH'.2.2.2.2.1 q hq t ht (by
        rw [hcol, ← hpq]; show p.2.val < r.2.val; omega)
  have hmemiff : ∀ p, p ∈ H ↔ p ∈ H' := by
    intro p
    constructor
    · intro hp
      obtain ⟨q, hq, hcol⟩ := col_ex H H' hH hH' p hp
      have : p = q := Prod.ext (row_eq p hp q hq hcol.symm) hcol.symm
      rw [this]; exact hq
    · intro hq
      obtain ⟨r, hr, hcol⟩ := col_ex H' H hH' hH p hq
      have : r = p := Prod.ext (row_eq r hr _ hq hcol) hcol
      rw [← this]; exact hr
  have hnd : ∀ H₁ : List ((Fin d → ZMod m) × Fin d), H₁.Pairwise (fun p q => p.2 < q.2) → H₁.Nodup :=
    fun H₁ h => h.imp (fun h' heq => by rw [heq] at h'; exact lt_irrefl _ h')
  have hperm : H.Perm H' := (List.perm_ext_iff_of_nodup (hnd H hH.2.2.1) (hnd H' hH'.2.2.1)).mpr hmemiff
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
    hH.2.2.1 hH'.2.2.1 hperm


lemma zmod_mul_val (q : ℕ) (p : ZMod m) (h : q * p.val < m) : ((q : ZMod m) * p).val = q * p.val := by
  rcases Nat.eq_zero_or_pos p.val with h0 | h0
  · have hp : p = 0 := (ZMod.val_eq_zero p).mp h0
    rw [hp, mul_zero, ZMod.val_zero, mul_zero]
  · have hq : q < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right q h0) h
    rw [ZMod.val_mul, ZMod.val_cast_of_lt hq, Nat.mod_eq_of_lt h]

lemma zmod_eq_mul_of_dvd (p c : ZMod m) (h : p.val ∣ c.val) :
    c = ((c.val / p.val : ℕ) : ZMod m) * p := by
  rcases Nat.eq_zero_or_pos p.val with h0 | h0
  · have hc : c.val = 0 := by rw [h0] at h; exact Nat.eq_zero_of_zero_dvd h
    rw [(ZMod.val_eq_zero c).mp hc, (ZMod.val_eq_zero p).mp h0, mul_zero]
  · apply ZMod.val_injective
    have e : c.val / p.val * p.val = c.val := Nat.div_mul_cancel h
    rw [zmod_mul_val _ _ (by rw [e]; exact ZMod.val_lt c), e]

variable (N : Submodule (ZMod m) (Fin d → ZMod m))

/-- Prefix of zeros before column `j`. -/
def pre (j : Fin d) (a : Fin d → ZMod m) : Prop := ∀ j', j' < j → a j' = 0

/-- The ideal of leading coefficients at column `j`. -/
def Icol (j : Fin d) : Set (ZMod m) := {c | ∃ a ∈ N, pre j a ∧ a j = c}

lemma Icol_sub {j : Fin d} {c c' : ZMod m} (h : c ∈ Icol N j) (h' : c' ∈ Icol N j) :
    c - c' ∈ Icol N j := by
  obtain ⟨a, ha, hpa, rfl⟩ := h
  obtain ⟨a', ha', hpa', rfl⟩ := h'
  exact ⟨a - a', N.sub_mem ha ha', fun j' hj' => by rw [Pi.sub_apply, hpa j' hj', hpa' j' hj', sub_zero],
    rfl⟩

lemma Icol_smul {j : Fin d} {c : ZMod m} (t : ZMod m) (h : c ∈ Icol N j) : t * c ∈ Icol N j := by
  obtain ⟨a, ha, hpa, rfl⟩ := h
  exact ⟨t • a, N.smul_mem t ha, fun j' hj' => by rw [Pi.smul_apply, hpa j' hj', smul_zero], rfl⟩

lemma Icol_neg {j : Fin d} {c : ZMod m} (h : c ∈ Icol N j) : -c ∈ Icol N j := by
  have := Icol_smul N (-1) h
  rwa [neg_one_mul] at this

open Classical in
/-- Column `j` carries a pivot. -/
def isPiv (j : Fin d) : Prop := ∃ c ∈ Icol N j, c ≠ 0

lemma exists_min (j : Fin d) (hj : isPiv N j) :
    ∃ p ∈ Icol N j, p ≠ 0 ∧ (∀ c ∈ Icol N j, p.val ∣ c.val) ∧ p.val ∣ m := by
  classical
  have hex : ∃ v, ∃ c ∈ Icol N j, c ≠ 0 ∧ c.val = v := by
    obtain ⟨c, hc, hc0⟩ := hj
    exact ⟨c.val, c, hc, hc0, rfl⟩
  obtain ⟨p, hp, hp0, hpv⟩ := Nat.find_spec hex
  have hmin : ∀ c ∈ Icol N j, c ≠ 0 → p.val ≤ c.val := by
    intro c hc hc0
    rw [hpv]
    exact Nat.find_min' hex ⟨c, hc, hc0, rfl⟩
  have hvpos : 0 < p.val := by
    rcases Nat.eq_zero_or_pos p.val with h | h
    · exact absurd ((ZMod.val_eq_zero p).mp h) hp0
    · exact h
  refine ⟨p, hp, hp0, fun c hc => ?_, ?_⟩
  · have e1 : c.val / p.val * p.val + c.val % p.val = c.val := Nat.div_add_mod' _ _
    have hqv : c.val / p.val * p.val ≤ c.val := Nat.div_mul_le_self _ _
    have hlt : c.val / p.val * p.val < m := lt_of_le_of_lt hqv (ZMod.val_lt c)
    have hel : c - ((c.val / p.val : ℕ) : ZMod m) * p ∈ Icol N j := Icol_sub N hc (Icol_smul N _ hp)
    have hval : (c - ((c.val / p.val : ℕ) : ZMod m) * p).val = c.val % p.val := by
      rw [ZMod.val_sub (by rw [zmod_mul_val _ _ hlt]; exact hqv), zmod_mul_val _ _ hlt]
      exact Nat.sub_eq_of_eq_add (by linarith [e1])
    by_contra hnd
    have hr : c.val % p.val ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hne : c - ((c.val / p.val : ℕ) : ZMod m) * p ≠ 0 := by
      intro h0; rw [h0, ZMod.val_zero] at hval; exact hr hval.symm
    have := hmin _ hel hne
    rw [hval] at this
    exact absurd (Nat.mod_lt c.val hvpos) (not_lt.mpr this)
  · have e2 : m / p.val * p.val + m % p.val = m := Nat.div_add_mod' _ _
    have hqv : m / p.val * p.val ≤ m := Nat.div_mul_le_self _ _
    by_contra hnd
    have hr : m % p.val ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hlt : m / p.val * p.val < m := by
      rcases lt_or_eq_of_le hqv with h | h
      · exact h
      · exfalso; apply hr
        calc m % p.val = (m / p.val * p.val) % p.val := by rw [h]
          _ = 0 := Nat.mul_mod_left _ _
    have hel : -(((m / p.val : ℕ) : ZMod m) * p) ∈ Icol N j := Icol_neg N (Icol_smul N _ hp)
    have hx0 : ((m / p.val : ℕ) : ZMod m) * p ≠ 0 := by
      intro h0
      have h1 := zmod_mul_val (m / p.val) p hlt
      rw [h0, ZMod.val_zero] at h1
      have hq0 : m / p.val = 0 := by
        rcases Nat.eq_zero_or_pos (m / p.val) with h | h
        · exact h
        · exfalso; have := Nat.mul_pos h hvpos; omega
      have : m < p.val := by
        rw [Nat.div_eq_zero_iff] at hq0
        rcases hq0 with h | h
        · omega
        · exact h
      exact absurd (ZMod.val_lt p) (not_lt.mpr this.le)
    have hval : (-(((m / p.val : ℕ) : ZMod m) * p)).val = m % p.val := by
      rw [ZMod.neg_val, if_neg hx0, zmod_mul_val _ _ hlt]
      exact Nat.sub_eq_of_eq_add (by linarith [e2])
    have hne : -(((m / p.val : ℕ) : ZMod m) * p) ≠ 0 := neg_ne_zero.mpr hx0
    have := hmin _ hel hne
    rw [hval] at this
    exact absurd (Nat.mod_lt m hvpos) (not_lt.mpr this)

open Classical in
/-- The chosen pivot value of column `j`. -/
noncomputable def pivv (j : Fin d) : ZMod m :=
  if h : isPiv N j then Classical.choose (exists_min N j h) else 0

lemma pivv_spec (j : Fin d) (h : isPiv N j) :
    pivv N j ∈ Icol N j ∧ pivv N j ≠ 0 ∧ (∀ c ∈ Icol N j, (pivv N j).val ∣ c.val) ∧
      (pivv N j).val ∣ m := by
  classical
  unfold pivv
  rw [dif_pos h]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (exists_min N j h)
  exact ⟨h1, h2, h3, h4⟩

lemma red_exists (j : Fin d) (hj : isPiv N j) :
    ∃ r ∈ N, pre j r ∧ r j = pivv N j ∧
      ∀ k : Fin d, j < k → isPiv N k → (r k).val < (pivv N k).val := by
  have main : ∀ c : ℕ, ∃ r ∈ N, pre j r ∧ r j = pivv N j ∧
      ∀ k : Fin d, j < k → k.val < c → isPiv N k → (r k).val < (pivv N k).val := by
    intro c
    induction c with
    | zero =>
      obtain ⟨a, ha, hpa, haj⟩ := (pivv_spec N j hj).1
      exact ⟨a, ha, hpa, haj, fun k _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
    | succ c ih =>
      obtain ⟨r, hr, hpr, hrj, hred⟩ := ih
      by_cases hcd : c < d
      · set k₀ : Fin d := ⟨c, hcd⟩ with hk₀
        by_cases hk : j < k₀ ∧ isPiv N k₀
        · obtain ⟨ρ, hρ, hpρ, hρk⟩ := (pivv_spec N k₀ hk.2).1
          have hp0 := (pivv_spec N k₀ hk.2).2.1
          have hvpos : 0 < (pivv N k₀).val := by
            rcases Nat.eq_zero_or_pos (pivv N k₀).val with h | h
            · exact absurd ((ZMod.val_eq_zero _).mp h) hp0
            · exact h
          set p := pivv N k₀ with hp
          set q := (r k₀).val / p.val with hq
          refine ⟨r - (q : ZMod m) • ρ, N.sub_mem hr (N.smul_mem _ hρ), fun j' hj' => ?_, ?_, ?_⟩
          · rw [Pi.sub_apply, Pi.smul_apply, hpr j' hj', hpρ j' (lt_trans hj' hk.1), smul_zero, sub_zero]
          · rw [Pi.sub_apply, Pi.smul_apply, hpρ j hk.1, smul_zero, sub_zero, hrj]
          · intro k hjk hkc hkp
            rcases Nat.lt_succ_iff_lt_or_eq.mp hkc with h | h
            · have hkk : k < k₀ := by rw [Fin.lt_def]; exact h
              rw [Pi.sub_apply, Pi.smul_apply, hpρ k hkk, smul_zero, sub_zero]
              exact hred k hjk h hkp
            · have hkk : k = k₀ := Fin.ext h
              rw [hkk]
              rw [Pi.sub_apply, Pi.smul_apply, hρk, smul_eq_mul]
              have e1 : (r k₀).val / p.val * p.val + (r k₀).val % p.val = (r k₀).val :=
                Nat.div_add_mod' _ _
              have hqv : (r k₀).val / p.val * p.val ≤ (r k₀).val := Nat.div_mul_le_self _ _
              have hlt : (r k₀).val / p.val * p.val < m := lt_of_le_of_lt hqv (ZMod.val_lt _)
              rw [ZMod.val_sub (by rw [zmod_mul_val _ _ hlt]; exact hqv), zmod_mul_val _ _ hlt]
              have : (r k₀).val - (r k₀).val / p.val * p.val = (r k₀).val % p.val :=
                Nat.sub_eq_of_eq_add (by linarith [e1])
              rw [this]
              exact Nat.mod_lt _ hvpos
        · refine ⟨r, hr, hpr, hrj, fun k hjk hkc hkp => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hkc with h | h
          · exact hred k hjk h hkp
          · have hkk : k = k₀ := Fin.ext h
            subst hkk
            exact absurd ⟨hjk, hkp⟩ hk
      · refine ⟨r, hr, hpr, hrj, fun k hjk _ hkp => hred k hjk (by omega) hkp⟩
  obtain ⟨r, hr, hpr, hrj, hred⟩ := main d
  exact ⟨r, hr, hpr, hrj, fun k hjk hkp => hred k hjk k.isLt hkp⟩

open Classical in
/-- The chosen reduced row of column `j`. -/
noncomputable def hrow (j : Fin d) : Fin d → ZMod m :=
  if h : isPiv N j then Classical.choose (red_exists N j h) else 0

lemma hrow_spec (j : Fin d) (h : isPiv N j) :
    hrow N j ∈ N ∧ pre j (hrow N j) ∧ hrow N j j = pivv N j ∧
      ∀ k : Fin d, j < k → isPiv N k → (hrow N j k).val < (pivv N k).val := by
  classical
  unfold hrow
  rw [dif_pos h]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (red_exists N j h)
  exact ⟨h1, h2, h3, h4⟩

open Classical in
/-- The Howell normal form. -/
noncomputable def howellList : List ((Fin d → ZMod m) × Fin d) :=
  (List.finRange d).filterMap (fun j => if isPiv N j then some (hrow N j, j) else none)

lemma mem_howellList (p : (Fin d → ZMod m) × Fin d) :
    p ∈ howellList N ↔ ∃ j, isPiv N j ∧ p = (hrow N j, j) := by
  classical
  unfold howellList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases h : isPiv N j
    · rw [if_pos h] at hj
      exact ⟨j, h, (Option.some.inj hj).symm⟩
    · rw [if_neg h] at hj
      exact absurd hj (by simp)
  · rintro ⟨j, h, rfl⟩
    exact ⟨j, List.mem_finRange j, by rw [if_pos h]⟩

lemma span_claim : ∀ t c : ℕ, d - c = t → ∀ a ∈ N, (∀ j' : Fin d, j'.val < c → a j' = 0) →
    a ∈ Submodule.span (ZMod m) {h | ∃ p ∈ howellList N, c ≤ p.2.val ∧ p.1 = h} := by
  intro t
  induction t with
  | zero =>
    intro c hc a _ hpre
    have : a = 0 := funext fun j => hpre j (by omega)
    rw [this]
    exact Submodule.zero_mem _
  | succ t ih =>
    intro c hc a ha hpre
    have hcd : c < d := by omega
    set j : Fin d := ⟨c, hcd⟩ with hjdef
    have hpj : pre j a := fun j' hj' => hpre j' hj'
    have hIa : a j ∈ Icol N j := ⟨a, ha, hpj, rfl⟩
    have hmono : Submodule.span (ZMod m) {h | ∃ p ∈ howellList N, c + 1 ≤ p.2.val ∧ p.1 = h} ≤
        Submodule.span (ZMod m) {h | ∃ p ∈ howellList N, c ≤ p.2.val ∧ p.1 = h} := by
      apply Submodule.span_mono
      rintro h ⟨p, hp, hc', rfl⟩
      exact ⟨p, hp, by omega, rfl⟩
    by_cases hpiv : isPiv N j
    · obtain ⟨_, _, hdiv, _⟩ := pivv_spec N j hpiv
      obtain ⟨hrN, hrpre, hrj, _⟩ := hrow_spec N j hpiv
      set t' : ZMod m := (((a j).val / (pivv N j).val : ℕ) : ZMod m) with ht'
      have haj : a j = t' * pivv N j := zmod_eq_mul_of_dvd _ _ (hdiv _ hIa)
      have h1 : a - t' • hrow N j ∈ Submodule.span (ZMod m)
          {h | ∃ p ∈ howellList N, c + 1 ≤ p.2.val ∧ p.1 = h} := by
        apply ih (c + 1) (by omega) _ (N.sub_mem ha (N.smul_mem _ hrN))
        intro j' hj'
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
        · rw [hpre j' h, hrpre j' (by rw [Fin.lt_def]; exact h), mul_zero, sub_zero]
        · have : j' = j := Fin.ext h
          rw [this, hrj, haj, sub_self]
      have h2 : hrow N j ∈ Submodule.span (ZMod m) {h | ∃ p ∈ howellList N, c ≤ p.2.val ∧ p.1 = h} :=
        Submodule.subset_span ⟨(hrow N j, j), (mem_howellList N _).mpr ⟨j, hpiv, rfl⟩, le_refl _, rfl⟩
      have : a = (a - t' • hrow N j) + t' • hrow N j := by abel
      rw [this]
      exact Submodule.add_mem _ (hmono h1) (Submodule.smul_mem _ _ h2)
    · have haj : a j = 0 := by
        by_contra h
        exact hpiv ⟨a j, hIa, h⟩
      apply hmono
      apply ih (c + 1) (by omega) a ha
      intro j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
      · exact hpre j' h
      · have : j' = j := Fin.ext h
        rw [this, haj]

theorem howell_exists : IsHowellNF N (howellList N) := by
  classical
  have hrowmem : ∀ p ∈ howellList N, p.1 ∈ N := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := (mem_howellList N p).mp hp
    exact (hrow_spec N j hj).1
  have hprow : ∀ p ∈ howellList N, ∀ j', j' < p.2 → p.1 j' = 0 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := (mem_howellList N p).mp hp
    exact (hrow_spec N j hj).2.1
  have hsub : ∀ j : Fin d, Submodule.span (ZMod m) {h | ∃ p ∈ howellList N, j ≤ p.2 ∧ p.1 = h} ≤
      {a | a ∈ N ∧ ∀ j', j' < j → a j' = 0} := by
    intro j a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, hjp, rfl⟩ := hx
      exact ⟨hrowmem p hp, fun j' hj' => hprow p hp j' (lt_of_lt_of_le hj' hjp)⟩
    | zero => exact ⟨N.zero_mem, fun _ _ => rfl⟩
    | add x y _ _ hx hy =>
      exact ⟨N.add_mem hx.1 hy.1, fun j' hj' => by rw [Pi.add_apply, hx.2 j' hj', hy.2 j' hj', add_zero]⟩
    | smul c x _ hx =>
      exact ⟨N.smul_mem c hx.1, fun j' hj' => by rw [Pi.smul_apply, hx.2 j' hj', smul_zero]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro h ⟨p, hp, rfl⟩
      exact hrowmem p hp
    · intro a ha
      have := span_claim N (d - 0) 0 rfl a ha (fun j' hj' => absurd hj' (Nat.not_lt_zero _))
      refine Submodule.span_mono ?_ this
      rintro h ⟨p, hp, _, rfl⟩
      exact ⟨p, hp, rfl⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := (mem_howellList N p).mp hp
    obtain ⟨_, hpre, hrj, _⟩ := hrow_spec N j hj
    exact ⟨by show hrow N j j ≠ 0; rw [hrj]; exact (pivv_spec N j hj).2.1, hpre⟩
  · unfold howellList
    apply List.Pairwise.filterMap _ _ (List.pairwise_lt_finRange d)
    intro a a' haa' b hb b' hb'
    by_cases h1 : isPiv N a
    · by_cases h2 : isPiv N a'
      · rw [if_pos h1] at hb; rw [if_pos h2] at hb'
        rw [← Option.some.inj hb, ← Option.some.inj hb']
        exact haa'
      · rw [if_neg h2] at hb'; exact absurd hb' (by simp)
    · rw [if_neg h1] at hb; exact absurd hb (by simp)
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := (mem_howellList N p).mp hp
    show (hrow N j j).val ∣ m
    rw [(hrow_spec N j hj).2.2.1]
    exact (pivv_spec N j hj).2.2.2
  · unfold howellList
    apply List.Pairwise.filterMap _ _ (List.pairwise_lt_finRange d)
    intro a a' haa' b hb b' hb'
    by_cases h1 : isPiv N a
    · by_cases h2 : isPiv N a'
      · rw [if_pos h1] at hb; rw [if_pos h2] at hb'
        rw [← Option.some.inj hb, ← Option.some.inj hb']
        show (hrow N a a').val < (hrow N a' a').val
        rw [(hrow_spec N a' h2).2.2.1]
        exact (hrow_spec N a h1).2.2.2 a' haa' h2
      · rw [if_neg h2] at hb'; exact absurd hb' (by simp)
    · rw [if_neg h1] at hb; exact absurd hb (by simp)
  · intro j a
    constructor
    · rintro ⟨ha, hpre⟩
      have := span_claim N (d - j.val) j.val rfl a ha (fun j' hj' => hpre j' (by rw [Fin.lt_def]; exact hj'))
      refine Submodule.span_mono ?_ this
      rintro h ⟨p, hp, hjp, rfl⟩
      exact ⟨p, hp, by rw [Fin.le_def]; exact hjp, rfl⟩
    · intro ha
      exact hsub j ha


section RREF

variable {n : ℕ}

lemma zmod2_ne_zero_eq_one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x; decide

lemma zmod2_val_lt_one (x : ZMod 2) (h : x.val < (1 : ZMod 2).val) : x = 0 := by
  revert x h; decide

theorem rref_exists (V : Submodule (ZMod 2) (Bits n)) : ∃ xs, IsRREFBasis V xs := by
  classical
  set H := howellList V with hHdef
  have hH : IsHowellNF V H := howell_exists V
  obtain ⟨hspan, hlead, hord, _, hred, _⟩ := hH
  set xs := H.map Prod.fst with hxs
  have hlen : xs.length = H.length := List.length_map _
  have hget : ∀ i : Fin xs.length, xs.get i = (H.get ⟨i.val, by rw [← hlen]; exact i.isLt⟩).1 := by
    intro i
    simp [hxs, List.get_eq_getElem]
  set piv : Fin xs.length → Fin n := fun i => (H.get ⟨i.val, by rw [← hlen]; exact i.isLt⟩).2 with hpiv
  have hmemH : ∀ i : Fin xs.length, H.get ⟨i.val, by rw [← hlen]; exact i.isLt⟩ ∈ H :=
    fun i => List.get_mem _ _
  have hmono : StrictMono piv := by
    intro i j hij
    have := (List.pairwise_iff_getElem.mp hord) i.val j.val (by rw [← hlen]; exact i.isLt)
      (by rw [← hlen]; exact j.isLt) hij
    simpa [hpiv, List.get_eq_getElem] using this
  have hone : ∀ i, xs.get i (piv i) = 1 := by
    intro i
    rw [hget]
    exact zmod2_ne_zero_eq_one _ (hlead _ (hmemH i)).1
  have hzero : ∀ i, ∀ j, j < piv i → xs.get i j = 0 := by
    intro i j hj
    rw [hget]
    exact (hlead _ (hmemH i)).2 j hj
  have hother : ∀ i i', i' ≠ i → xs.get i' (piv i) = 0 := by
    intro i i' hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hget]
      have := (List.pairwise_iff_getElem.mp hred) i'.val i.val (by rw [← hlen]; exact i'.isLt)
        (by rw [← hlen]; exact i.isLt) h
      apply zmod2_val_lt_one
      have h1 : (H[i.val]'(by rw [← hlen]; exact i.isLt)).1 (H[i.val]'(by rw [← hlen]; exact i.isLt)).2 = 1 :=
        zmod2_ne_zero_eq_one _ (hlead _ (List.getElem_mem _)).1
      simp only [List.get_eq_getElem, hpiv] at this ⊢
      rw [h1] at this
      exact this
    · exact hzero i' (piv i) (hmono h)
  refine ⟨xs, ?_, ?_, piv, hmono, fun i => ⟨hone i, hzero i, fun i' hi' => hother i i' hi'⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrFun hg (piv i)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at this
    · rw [Pi.smul_apply, hone, smul_eq_mul, mul_one] at this
      exact this
    · intro b _ hb
      rw [Pi.smul_apply, hother i b hb, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [← hspan]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, hxs, List.mem_map]

theorem rref_unique (V : Submodule (ZMod 2) (Bits n)) (xs ys : List (Bits n))
    (hx : IsRREFBasis V xs) (hy : IsRREFBasis V ys) : xs = ys := by
  classical
  have toHowell : ∀ zs : List (Bits n), IsRREFBasis V zs → ∃ piv : Fin zs.length → Fin n,
      IsHowellNF V (List.ofFn fun i => (zs.get i, piv i)) := by
    intro zs hz
    obtain ⟨hli, hspan, piv, hmono, hp⟩ := hz
    refine ⟨piv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hspan]
      congr 1
      ext x
      simp only [Set.mem_setOf_eq, List.mem_ofFn]
      constructor
      · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact List.get_mem _ _
      · intro hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
    · intro p hp'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp'
      exact ⟨by show zs.get i (piv i) ≠ 0; rw [(hp i).1]; exact one_ne_zero, (hp i).2.1⟩
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact hmono hij
    · intro p hp'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp'
      show (zs.get i (piv i)).val ∣ 2
      rw [(hp i).1]
      decide
    · rw [List.pairwise_ofFn]
      intro i j hij
      show (zs.get i (piv j)).val < (zs.get j (piv j)).val
      rw [(hp j).2.2 i (ne_of_lt hij), (hp j).1]
      decide
    · intro j a
      constructor
      · rintro ⟨ha, hpre⟩
        rw [← hspan] at ha
        have ha' : a ∈ Submodule.span (ZMod 2) (Set.range zs.get) := by
          convert ha using 2
          ext x
          simp only [Set.mem_range, Set.mem_setOf_eq]
          constructor
          · rintro ⟨i, rfl⟩; exact List.get_mem _ _
          · intro hx; exact List.mem_iff_get.mp hx
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ha'
        have hci : ∀ i, piv i < j → c i = 0 := by
          intro i hi
          have := congrFun hc (piv i)
          rw [Finset.sum_apply, Finset.sum_eq_single i] at this
          · rw [Pi.smul_apply, (hp i).1, smul_eq_mul, mul_one, hpre _ hi] at this
            exact this
          · intro b _ hb
            rw [Pi.smul_apply, (hp i).2.2 b hb, smul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [← hc]
        apply Submodule.sum_mem
        intro i _
        by_cases hi : piv i < j
        · rw [hci i hi, zero_smul]; exact Submodule.zero_mem _
        · push Not at hi
          apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨(zs.get i, piv i), List.mem_ofFn.mpr ⟨i, rfl⟩, hi, rfl⟩
      · intro ha
        induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨p, hp', hjp, rfl⟩ := hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp'
          refine ⟨?_, fun j' hj' => (hp i).2.1 j' (lt_of_lt_of_le hj' hjp)⟩
          rw [← hspan]
          exact Submodule.subset_span (List.get_mem _ _)
        | zero => exact ⟨V.zero_mem, fun _ _ => rfl⟩
        | add x y _ _ hx hy =>
          exact ⟨V.add_mem hx.1 hy.1, fun j' hj' => by rw [Pi.add_apply, hx.2 j' hj', hy.2 j' hj', add_zero]⟩
        | smul c x _ hx =>
          exact ⟨V.smul_mem c hx.1, fun j' hj' => by rw [Pi.smul_apply, hx.2 j' hj', smul_zero]⟩
  obtain ⟨px, hHx⟩ := toHowell xs hx
  obtain ⟨py, hHy⟩ := toHowell ys hy
  have := howell_unique V _ _ hHx hHy
  have e := congrArg (List.map Prod.fst) this
  simp only [List.map_ofFn] at e
  have ex : List.ofFn (Prod.fst ∘ fun i => (xs.get i, px i)) = xs := List.ofFn_get xs
  have ey : List.ofFn (Prod.fst ∘ fun i => (ys.get i, py i)) = ys := List.ofFn_get ys
  rw [← ex, ← ey]
  exact e

end RREF


end P2M_H

namespace P2M_P6

open P2M_thm7 P2M_prop10 P2M_H

lemma isDCP_nfOp {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) : IsDCP (nfOp k s M x) :=
  isDCP_w8_smul k (isDCP_mul (isDCP_Dsm s M) (isDCP_Xs x))

lemma symzd_add {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (ZMod 2)} (h : IsSymZD M) (h' : IsSymZD M') :
    IsSymZD (M + M') := by
  refine ⟨?_, fun i => by simp [h.2 i, h'.2 i]⟩
  unfold Matrix.IsSymm
  rw [Matrix.transpose_add, h.1.eq, h'.1.eq]

lemma nf_unique {n : ℕ} (k k' : ZMod 8) (s s' : Fin n → ZMod 4) (M M' : Matrix (Fin n) (Fin n) (ZMod 2))
    (x x' : Bits n) (hM : IsSymZD M) (hM' : IsSymZD M') (h : nfOp k s M x = nfOp k' s' M' x') :
    k = k' ∧ s = s' ∧ M = M' ∧ x = x' := by
  obtain ⟨p, _, huniq⟩ := proposition_2 (nfOp k s M x) (isDCP_nfOp k s M x)
  have h1 := huniq (k, s, M, x) ⟨hM, rfl⟩
  have h2 := huniq (k', s', M', x') ⟨hM', h⟩
  have := h1.trans h2.symm
  simp only [Prod.mk.injEq] at this
  exact this

lemma iota_nf {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) : iotaD (nfOp k s M 0) = iotaVec k s M := by
  have hP : ∃ w, ∃ (k' : ZMod 8) (s' : Fin n → ZMod 4) (M' : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M' ∧ nfOp k s M 0 = nfOp k' s' M' 0 ∧ w = iotaVec k' s' M' :=
    ⟨_, k, s, M, hM, rfl, rfl⟩
  obtain ⟨k', s', M', hM', he, hw⟩ := Classical.epsilon_spec hP
  obtain ⟨rfl, rfl, rfl, -⟩ := nf_unique k k' s s' M M' 0 0 hM hM' he
  exact hw

lemma phiSM_zero {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    phiSM s M 0 = 0 := by
  simp [phiSM, bitCast]

lemma nf_mul0 {n : ℕ} (k k' : ZMod 8) (s s' : Fin n → ZMod 4) (M M' : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (hM' : IsSymZD M') :
    nfOp k s M 0 * nfOp k' s' M' 0 = nfOp (k + k') (s + s') (M + M') 0 := by
  rw [((proposition_D_1 (n := n)).2 k k' s s' M M' 0 0 hM hM').1, phiSM_zero, add_zero]
  congr 1
  · simp
  · funext i
    simp [bitCast, Matrix.mulVec_zero]

lemma nf_inv0 {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) : (nfOp k s M 0)⁻¹ = nfOp (-k) (-s) M 0 := by
  rw [((proposition_D_1 (n := n)).2 k 0 s 0 M M 0 0 hM hM).2.1, phiSM_zero]
  congr 1
  · simp
  · funext i
    simp [bitCast, Matrix.mulVec_zero]

lemma iotaVec_add {n : ℕ} (k k' : ZMod 8) (s s' : Fin n → ZMod 4) (M M' : Matrix (Fin n) (Fin n) (ZMod 2)) :
    iotaVec (k + k') (s + s') (M + M') = iotaVec k s M + iotaVec k' s' M' := by
  have hs : ∀ a b : ZMod 4, (2 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) =
      2 * ((a.val : ℕ) : ZMod 8) + 2 * ((b.val : ℕ) : ZMod 8) := by decide
  have hm : ∀ a b : ZMod 2, (4 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) =
      4 * ((a.val : ℕ) : ZMod 8) + 4 * ((b.val : ℕ) : ZMod 8) := by decide
  funext j
  simp only [iotaVec, Pi.add_apply]
  split_ifs with h0 h1
  · rfl
  · exact hs _ _
  · rcases h : (pairsLex n)[j.val - n - 1]? with _ | p
    · simp
    · simp only [Matrix.add_apply]
      exact hm _ _

lemma iotaVec_zero {n : ℕ} : iotaVec (0 : ZMod 8) (0 : Fin n → ZMod 4) 0 = 0 := by
  funext j
  simp only [iotaVec, Pi.zero_apply]
  split_ifs with h0 h1
  · rfl
  · simp
  · rcases h : (pairsLex n)[j.val - n - 1]? with _ | p
    · simp
    · simp

lemma pairsLex_length (n : ℕ) : (pairsLex n).length = n.choose 2 := by
  induction n with
  | zero => simp [pairsLex]
  | succ n ih =>
    have e1 : ∀ a : Fin n, ((((0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ)).filter
        fun b => a.succ < b).length = ((List.finRange n).filter fun b => a < b).length := by
      intro a
      rw [List.filter_cons]
      have h0 : ¬ (a.succ < (0 : Fin (n + 1))) := by simp
      simp only [h0, decide_false, Bool.false_eq_true, if_false]
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro b _
      simp [Fin.succ_lt_succ_iff]
    have e0 : ((((0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ)).filter
        fun b => (0 : Fin (n + 1)) < b).length = n := by
      rw [List.filter_cons]
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, if_false]
      rw [List.filter_map, List.length_map]
      have : (List.finRange n).filter ((fun b => decide ((0 : Fin (n + 1)) < b)) ∘ Fin.succ) =
          List.finRange n := by
        apply List.filter_eq_self.mpr
        intro b _
        simp [Fin.succ_pos]
      rw [this, List.length_finRange]
    unfold pairsLex at ih ⊢
    rw [List.finRange_succ, List.flatMap_cons, List.length_append, List.length_map, e0,
      List.flatMap_map]
    have e2 : ((List.finRange n).flatMap fun a => ((((0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ)).filter
        fun b => a.succ < b).map fun b => (a.succ, b)).length =
        ((List.finRange n).flatMap fun a => ((List.finRange n).filter fun b => a < b).map
          fun b => (a, b)).length := by
      rw [List.length_flatMap, List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro a _
      simp only [List.length_map]
      exact e1 a
    rw [e2, ih, Nat.choose_succ_succ, Nat.choose_one_right]

lemma iotaVec_inj {n : ℕ} (k k' : ZMod 8) (s s' : Fin n → ZMod 4) (M M' : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (hM' : IsSymZD M') (h : iotaVec k s M = iotaVec k' s' M') :
    k = k' ∧ s = s' ∧ M = M' := by
  have hd : ∀ j : ℕ, j < 1 + n + n.choose 2 → j < dimIota n := fun j hj => by unfold dimIota; exact hj
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h ⟨0, hd 0 (by omega)⟩
    simpa [iotaVec] using this
  · funext i
    have := congrFun h ⟨i.val + 1, hd _ (by omega)⟩
    simp only [iotaVec] at this
    rw [dif_neg (by simp), dif_pos (by simp <;> omega), dif_neg (by simp), dif_pos (by simp <;> omega)] at this
    have e : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
    simp only [e] at this
    have key : ∀ a b : ZMod 4, (2 : ZMod 8) * ((a.val : ℕ) : ZMod 8) = 2 * ((b.val : ℕ) : ZMod 8) → a = b := by
      decide
    exact key _ _ this
  · have hsym : ∀ (N : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD N → ∀ a b, N a b = N b a := by
      intro N hN a b
      have := congrFun (congrFun hN.1 b) a
      simpa [Matrix.transpose_apply] using this
    have hpair : ∀ a b : Fin n, a < b → M a b = M' a b := by
      intro a b hab
      have hmem : (a, b) ∈ pairsLex n := by
        unfold pairsLex
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨a, b, hab, rfl⟩
      obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hmem
      have htl : t < n.choose 2 := by rw [← pairsLex_length]; exact ht
      have := congrFun h ⟨n + 1 + t, hd _ (by omega)⟩
      simp only [iotaVec] at this
      rw [dif_neg (by simp), dif_neg (by simp <;> omega), dif_neg (by simp), dif_neg (by simp <;> omega)] at this
      have hidx : n + 1 + t - n - 1 = t := by omega
      simp only [hidx, List.getElem?_eq_getElem ht, hget] at this
      have key : ∀ a b : ZMod 2, (4 : ZMod 8) * ((a.val : ℕ) : ZMod 8) = 4 * ((b.val : ℕ) : ZMod 8) → a = b := by
        decide
      exact key _ _ this
    ext a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact hpair a b hab
    · rw [hM.2 a, hM'.2 a]
    · rw [hsym M hM a b, hsym M' hM' a b]
      exact hpair b a hab

end P2M_P6

namespace P2M_P6

open P2M_thm7 P2M_prop10 P2M_H

lemma Xs_self {n : ℕ} (x : Bits n) : Xs x * Xs x = 1 := by
  rw [← Xs_add, add_self_bits, Xs_zero]

lemma diag_part {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U * Xs (piX U) = nfOp k s M 0 := by
  obtain ⟨k, s, M, hM, hU'⟩ := piX_spec U hU
  refine ⟨k, s, M, hM, ?_⟩
  set x := piX U with hx
  rw [hU', nfOp, nfOp, Matrix.smul_mul, Matrix.mul_assoc, Xs_self, Xs_zero]

lemma piX_of_diag {n : ℕ} (U : Mat n) (hU : IsDCP U) (hd : U.IsDiag) : piX U = 0 := by
  classical
  obtain ⟨k, s, M, hM, hU'⟩ := piX_spec U hU
  set x := piX U with hxdef
  by_contra hx
  have h1 := mulVec_ket_apply U 0 x
  have h2 : U.mulVec (ket 0) x = w8 k * (Complex.I ^ (phiSM s M x).val * ket 0 (x + x)) := by
    rw [hU']
    exact nfOp_mulVec k s M hM _ _ _
  rw [add_self_bits] at h2
  have h3 : U x 0 = 0 := hd hx
  rw [h1, h3] at h2
  have : (ket 0 : Bits n → ℂ) 0 = 1 := by simp [ket]
  rw [this, mul_one] at h2
  exact mul_ne_zero (w8_ne_zero k) (pow_ne_zero _ Complex.I_ne_zero) h2.symm

lemma diag_nf {n : ℕ} (U : Mat n) (hU : IsDCP U) (hd : U.IsDiag) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U = nfOp k s M 0 := by
  obtain ⟨k, s, M, hM, hU'⟩ := piX_spec U hU
  rw [piX_of_diag U hU hd] at hU'
  exact ⟨k, s, M, hM, hU'⟩

/-- A diagonal DCP operator (normal form with `x = 0`). -/
def IsDD {n : ℕ} (U : Mat n) : Prop :=
  ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M 0

lemma iota_mul {n : ℕ} {U V : Mat n} (hU : IsDD U) (hV : IsDD V) :
    IsDD (U * V) ∧ iotaD (U * V) = iotaD U + iotaD V := by
  obtain ⟨k, s, M, hM, rfl⟩ := hU
  obtain ⟨k', s', M', hM', rfl⟩ := hV
  rw [nf_mul0 k k' s s' M M' hM hM']
  refine ⟨⟨_, _, _, symzd_add hM hM', rfl⟩, ?_⟩
  rw [iota_nf _ _ _ (symzd_add hM hM'), iota_nf _ _ _ hM, iota_nf _ _ _ hM', iotaVec_add]

lemma one_nf {n : ℕ} : (1 : Mat n) = nfOp 0 0 0 0 := by
  have hz : IsSymZD (0 : Matrix (Fin n) (Fin n) (ZMod 2)) := ⟨by simp [Matrix.IsSymm], fun _ => rfl⟩
  rw [nfOp, Xs_zero, Matrix.mul_one, ← diag_eq_dsm 0 0 hz, w8_zero, one_smul]
  have h0 : ∀ y : Bits n, phiSM (0 : Fin n → ZMod 4) 0 y = 0 := fun y => by simp [phiSM, bitCast]
  simp only [h0, ZMod.val_zero, Nat.cast_zero, mul_zero, w8_zero]
  exact Matrix.diagonal_one.symm

lemma IsDD_one {n : ℕ} : IsDD (1 : Mat n) :=
  ⟨0, 0, 0, ⟨by simp [Matrix.IsSymm], fun _ => rfl⟩, one_nf⟩

lemma iota_one {n : ℕ} : iotaD (1 : Mat n) = 0 := by
  have hz : IsSymZD (0 : Matrix (Fin n) (Fin n) (ZMod 2)) := ⟨by simp [Matrix.IsSymm], fun _ => rfl⟩
  rw [one_nf, iota_nf _ _ _ hz, iotaVec_zero]

lemma iota_inj {n : ℕ} {U V : Mat n} (hU : IsDD U) (hV : IsDD V) (h : iotaD U = iotaD V) : U = V := by
  obtain ⟨k, s, M, hM, rfl⟩ := hU
  obtain ⟨k', s', M', hM', rfl⟩ := hV
  rw [iota_nf _ _ _ hM, iota_nf _ _ _ hM'] at h
  obtain ⟨rfl, rfl, rfl⟩ := iotaVec_inj k k' s s' M M' hM hM' h
  rfl

lemma IsDD_of_delta {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) (δ : (Mat n)ˣ)
    (hδ : δ ∈ DeltaG G) : IsDD (δ : Mat n) :=
  diag_nf _ ⟨δ, hGD (Subgroup.mem_inf.mp hδ).1, rfl⟩ (isDiag_of_DiagUnits δ (Subgroup.mem_inf.mp hδ).2)

lemma iota_pow {n : ℕ} {U : Mat n} (hU : IsDD U) (k : ℕ) : IsDD (U ^ k) ∧ iotaD (U ^ k) = k • iotaD U := by
  induction k with
  | zero => rw [pow_zero, zero_smul]; exact ⟨IsDD_one, iota_one⟩
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := iota_mul ih.1 hU
    refine ⟨h1, ?_⟩
    rw [h2, ih.2, succ_nsmul]

lemma iotaDelta_image {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n)
    (v : Fin (dimIota n) → ZMod 8) (hv : v ∈ iotaDelta G) :
    ∃ δ ∈ DeltaG G, iotaD (δ : Mat n) = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ, hδ, rfl⟩ := hx
    exact ⟨δ, hδ, rfl⟩
  | zero => exact ⟨1, (DeltaG G).one_mem, by rw [Units.val_one, iota_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨δ₁, h₁, rfl⟩ := hx
    obtain ⟨δ₂, h₂, rfl⟩ := hy
    refine ⟨δ₁ * δ₂, (DeltaG G).mul_mem h₁ h₂, ?_⟩
    rw [Units.val_mul]
    exact (iota_mul (IsDD_of_delta G hGD δ₁ h₁) (IsDD_of_delta G hGD δ₂ h₂)).2
  | smul c x _ hx =>
    obtain ⟨δ, hδ, rfl⟩ := hx
    refine ⟨δ ^ c.val, (DeltaG G).pow_mem hδ _, ?_⟩
    rw [Units.val_pow_eq_pow_val, (iota_pow (IsDD_of_delta G hGD δ hδ) c.val).2]
    conv_rhs => rw [← ZMod.natCast_zmod_val c]
    rw [Nat.cast_smul_eq_nsmul]

lemma XG_image {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) (x : Bits n) (hx : x ∈ XG G) :
    ∃ g ∈ G, piX (g : Mat n) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨g, hg, rfl⟩
  | zero => exact ⟨1, G.one_mem, pi_one_G⟩
  | add y z _ _ hy hz =>
    obtain ⟨g₁, h₁, rfl⟩ := hy
    obtain ⟨g₂, h₂, rfl⟩ := hz
    exact ⟨g₁ * g₂, G.mul_mem h₁ h₂, pi_mul_D g₁ g₂ (hGD h₁) (hGD h₂)⟩
  | smul c y _ hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    rcases zmod2_cases c with rfl | rfl
    · exact ⟨1, G.one_mem, by rw [pi_one_G, zero_smul]⟩
    · exact ⟨g, hg, by rw [one_smul]⟩

end P2M_P6

namespace P2M_P6

open P2M_thm7 P2M_prop10 P2M_H

lemma rem_exists {m d : ℕ} [NeZero m] (N : Submodule (ZMod m) (Fin d → ZMod m)) (a : Fin d → ZMod m) :
    ∃ v ∈ N, ∀ k : Fin d, isPiv N k → ((a - v) k).val < (pivv N k).val := by
  have main : ∀ c : ℕ, ∃ v ∈ N, ∀ k : Fin d, k.val < c → isPiv N k → ((a - v) k).val < (pivv N k).val := by
    intro c
    induction c with
    | zero => exact ⟨0, N.zero_mem, fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩
    | succ c ih =>
      obtain ⟨v, hv, hred⟩ := ih
      by_cases hcd : c < d
      · set k₀ : Fin d := ⟨c, hcd⟩ with hk₀
        by_cases hk : isPiv N k₀
        · obtain ⟨hrN, hrpre, hrk, _⟩ := hrow_spec N k₀ hk
          have hp0 := (pivv_spec N k₀ hk).2.1
          have hvpos : 0 < (pivv N k₀).val := by
            rcases Nat.eq_zero_or_pos (pivv N k₀).val with h | h
            · exact absurd ((ZMod.val_eq_zero _).mp h) hp0
            · exact h
          set p := pivv N k₀ with hp
          set q := ((a - v) k₀).val / p.val with hq
          refine ⟨v + (q : ZMod m) • hrow N k₀, N.add_mem hv (N.smul_mem _ hrN), fun k hkc hkp => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hkc with h | h
          · have hkk : k < k₀ := by rw [Fin.lt_def]; exact h
            have e : (a - (v + (q : ZMod m) • hrow N k₀)) k = (a - v) k := by
              rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hrpre k hkk, smul_zero, add_zero,
                Pi.sub_apply]
            rw [e]
            exact hred k h hkp
          · have hkk : k = k₀ := Fin.ext h
            rw [hkk]
            have e : (a - (v + (q : ZMod m) • hrow N k₀)) k₀ = (a - v) k₀ - (q : ZMod m) * p := by
              rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hrk, smul_eq_mul, Pi.sub_apply]
              ring
            rw [e]
            have e1 : ((a - v) k₀).val / p.val * p.val + ((a - v) k₀).val % p.val = ((a - v) k₀).val :=
              Nat.div_add_mod' _ _
            have hqv : ((a - v) k₀).val / p.val * p.val ≤ ((a - v) k₀).val := Nat.div_mul_le_self _ _
            have hlt : ((a - v) k₀).val / p.val * p.val < m := lt_of_le_of_lt hqv (ZMod.val_lt _)
            rw [ZMod.val_sub (by rw [zmod_mul_val _ _ hlt]; exact hqv), zmod_mul_val _ _ hlt]
            have : ((a - v) k₀).val - ((a - v) k₀).val / p.val * p.val = ((a - v) k₀).val % p.val :=
              Nat.sub_eq_of_eq_add (by linarith [e1])
            rw [this]
            exact Nat.mod_lt _ hvpos
        · refine ⟨v, hv, fun k hkc hkp => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hkc with h | h
          · exact hred k h hkp
          · have hkk : k = k₀ := Fin.ext h
            rw [hkk] at hkp
            exact absurd hkp hk
      · exact ⟨v, hv, fun k hkc hkp => hred k (by omega) hkp⟩
  obtain ⟨v, hv, hred⟩ := main d
  exact ⟨v, hv, fun k hkp => hred k k.isLt hkp⟩

lemma piX_unit_pow {n : ℕ} (u : (Mat n)ˣ) (hu : u ∈ DCPGroup n) (k : ℕ) :
    piX ((u ^ k : (Mat n)ˣ) : Mat n) = k • piX (u : Mat n) := by
  induction k with
  | zero => rw [pow_zero, zero_smul]; exact pi_one_G
  | succ k ih =>
    rw [pow_succ, pi_mul_D _ _ ((DCPGroup n).pow_mem hu k) hu, ih, succ_nsmul]

lemma piX_listprod {n : ℕ} (l : List (Mat n)ˣ) (hl : ∀ u ∈ l, u ∈ DCPGroup n) :
    l.prod ∈ DCPGroup n ∧ piX ((l.prod : (Mat n)ˣ) : Mat n) = (l.map (fun u : (Mat n)ˣ => piX (u : Mat n))).sum := by
  induction l with
  | nil => exact ⟨(DCPGroup n).one_mem, by simpa using pi_one_G⟩
  | cons u t ih =>
    have hu := hl u (List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    refine ⟨by rw [List.prod_cons]; exact (DCPGroup n).mul_mem hu h1, ?_⟩
    rw [List.prod_cons, pi_mul_D _ _ hu h1, h2]
    simp

end P2M_P6

namespace P2M_P6

open P2M_thm7 P2M_prop10 P2M_H

lemma delta_mem {n : ℕ} {G : Subgroup (Mat n)ˣ} {δ : (Mat n)ˣ} (h : δ ∈ DeltaG G) : δ ∈ G :=
  (Subgroup.mem_inf.mp h).1

lemma iota_inv {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) (δ : (Mat n)ˣ) (hδ : δ ∈ DeltaG G) :
    iotaD ((δ⁻¹ : (Mat n)ˣ) : Mat n) = -iotaD (δ : Mat n) := by
  have hinvDD : IsDD ((δ⁻¹ : (Mat n)ˣ) : Mat n) := IsDD_of_delta G hGD δ⁻¹ ((DeltaG G).inv_mem hδ)
  have := (iota_mul hinvDD (IsDD_of_delta G hGD δ hδ)).2
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, iota_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem canon_exists {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) :
    ∃ R : CanonRep n, IsCanonRep G R := by
  classical
  obtain ⟨xs, hxs⟩ := rref_exists (XG G)
  have hH : IsHowellNF (iotaDelta G) (howellList (iotaDelta G)) := howell_exists _
  have hlift : ∀ x ∈ XG G, ∃ h : Mat n, (∃ g ∈ G, (g : Mat n) = h) ∧ piX h = x ∧
      HowellReduced (howellList (iotaDelta G)) (iotaD (h * Xs x)) := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := XG_image G hGD x hx
    have hgD : IsDCP (g : Mat n) := ⟨g, hGD hg, rfl⟩
    obtain ⟨k, s, M, hM, hD⟩ := diag_part (g : Mat n) hgD
    rw [hgx] at hD
    have hDD : IsDD ((g : Mat n) * Xs x) := ⟨k, s, M, hM, hD⟩
    obtain ⟨v, hv, hred⟩ := rem_exists (iotaDelta G) (iotaD ((g : Mat n) * Xs x))
    obtain ⟨δ, hδ, hδv⟩ := iotaDelta_image G hGD v hv
    have hδG := delta_mem hδ
    have hinvDD : IsDD ((δ⁻¹ : (Mat n)ˣ) : Mat n) := IsDD_of_delta G hGD δ⁻¹ ((DeltaG G).inv_mem hδ)
    refine ⟨((δ⁻¹ * g : (Mat n)ˣ) : Mat n), ⟨δ⁻¹ * g, G.mul_mem (G.inv_mem hδG) hg, rfl⟩, ?_, ?_⟩
    · rw [pi_mul_D _ _ (hGD (G.inv_mem hδG)) (hGD hg), pi_inv_D δ (hGD hδG),
        piX_of_diag _ ⟨δ, hGD hδG, rfl⟩ (isDiag_of_DiagUnits δ (Subgroup.mem_inf.mp hδ).2), zero_add,
        hgx]
    · have e : ((δ⁻¹ * g : (Mat n)ˣ) : Mat n) * Xs x = ((δ⁻¹ : (Mat n)ˣ) : Mat n) * ((g : Mat n) * Xs x) := by
        rw [Units.val_mul, Matrix.mul_assoc]
      rw [e, (iota_mul hinvDD hDD).2, iota_inv G hGD δ hδ, hδv]
      intro p hp
      obtain ⟨j, hj, rfl⟩ := (mem_howellList _ p).mp hp
      have := hred j hj
      show ((-v + iotaD ((g : Mat n) * Xs x)) j).val < (hrow (iotaDelta G) j j).val
      rw [(hrow_spec _ j hj).2.2.1, neg_add_eq_sub]
      exact this
  have hxsmem : ∀ x ∈ xs, x ∈ XG G := fun x hx => by
    rw [← hxs.2.1]; exact Submodule.subset_span hx
  let liftOf : Bits n → Mat n := fun x => if hx : x ∈ XG G then Classical.choose (hlift x hx) else 0
  refine ⟨⟨xs, howellList (iotaDelta G), xs.map liftOf⟩, hxs, hH, ?_⟩
  show List.Forall₂ _ (xs.map liftOf) xs
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  intro x hx
  simp only [liftOf, dif_pos (hxsmem x hx)]
  exact Classical.choose_spec (hlift x (hxsmem x hx))

end P2M_P6

namespace P2M_P6

open P2M_thm7 P2M_prop10 P2M_H

theorem canon_le {n : ℕ} (G G' : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n) (hGD' : G' ≤ DCPGroup n)
    (R : CanonRep n) (hR : IsCanonRep G R) (hR' : IsCanonRep G' R) : G ≤ G' := by
  classical
  obtain ⟨hb, hh, hl⟩ := hR
  obtain ⟨_, hh', hl'⟩ := hR'
  have hI : iotaDelta G = iotaDelta G' := by rw [← hh.1, ← hh'.1]
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hl
  obtain ⟨_, hget'⟩ := List.forall₂_iff_get.mp hl'
  have hu : ∀ i : Fin R.basis.length, ∃ u : (Mat n)ˣ, u ∈ G ∧ u ∈ G' ∧
      piX (u : Mat n) = R.basis.get i := by
    intro i
    obtain ⟨⟨u, hu, hue⟩, hpi, _⟩ := hget i.val (by rw [hlen]; exact i.isLt) i.isLt
    obtain ⟨⟨u', hu', hue'⟩, _, _⟩ := hget' i.val (by rw [hlen]; exact i.isLt) i.isLt
    have : u = u' := Units.ext (hue.trans hue'.symm)
    refine ⟨u, hu, this ▸ hu', by rw [hue]; exact hpi⟩
  choose u huG huG' hupi using hu
  intro g hg
  have hpg : piX (g : Mat n) ∈ Submodule.span (ZMod 2) (Set.range R.basis.get) := by
    have h1 : piX (g : Mat n) ∈ XG G := Submodule.subset_span ⟨g, hg, rfl⟩
    rw [← hb.2.1] at h1
    convert h1 using 2
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact List.get_mem _ _
    · intro hx; exact List.mem_iff_get.mp hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hpg
  set lst : List (Mat n)ˣ := List.ofFn (fun i => u i ^ (c i).val) with hlst
  have hlstG : ∀ v ∈ lst, v ∈ G := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact G.pow_mem (huG i) _
  have hlstG' : ∀ v ∈ lst, v ∈ G' := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact G'.pow_mem (huG' i) _
  have hg'G : lst.prod ∈ G := G.list_prod_mem hlstG
  have hg'G' : lst.prod ∈ G' := G'.list_prod_mem hlstG'
  have hpig' : piX ((lst.prod : (Mat n)ˣ) : Mat n) = piX (g : Mat n) := by
    have hsum : (lst.map (fun u : (Mat n)ˣ => piX (u : Mat n))).sum =
        ∑ i, piX ((u i ^ (c i).val : (Mat n)ˣ) : Mat n) := by
      simp only [hlst, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    rw [(piX_listprod lst (fun v hv => hGD (hlstG v hv))).2, ← hc, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [piX_unit_pow _ (hGD (huG i)), hupi i]
    conv_rhs => rw [← ZMod.natCast_zmod_val (c i)]
    rw [Nat.cast_smul_eq_nsmul]
  set δ := g * (lst.prod)⁻¹ with hδ
  have hδG : δ ∈ G := G.mul_mem hg (G.inv_mem hg'G)
  have hpiδ : piX (δ : Mat n) = 0 := by
    rw [hδ, pi_mul_D _ _ (hGD hg) (hGD (G.inv_mem hg'G)), pi_inv_D _ (hGD hg'G), hpig', add_self_bits]
  have hδΔ : δ ∈ DeltaG G := delta_of_pi_zero G hGD δ hδG hpiδ
  have hmem : iotaD (δ : Mat n) ∈ iotaDelta G' := by
    rw [← hI]; exact Submodule.subset_span ⟨δ, hδΔ, rfl⟩
  obtain ⟨δ', hδ', hδ'v⟩ := iotaDelta_image G' hGD' _ hmem
  have heq : (δ' : Mat n) = δ := iota_inj (IsDD_of_delta G' hGD' δ' hδ') (IsDD_of_delta G hGD δ hδΔ) hδ'v
  have hδG' : δ ∈ G' := by
    rw [← Units.ext heq]; exact delta_mem hδ'
  have : g = δ * lst.prod := by rw [hδ, inv_mul_cancel_right]
  rw [this]
  exact G'.mul_mem hδG' hg'G'

theorem canon_unique_same {n : ℕ} (G : Subgroup (Mat n)ˣ) (hGD : G ≤ DCPGroup n)
    (R R' : CanonRep n) (hR : IsCanonRep G R) (hR' : IsCanonRep G R') : R = R' := by
  classical
  rcases R with ⟨b, hw, l⟩
  rcases R' with ⟨b', hw', l'⟩
  obtain ⟨hb, hh, hl⟩ := hR
  obtain ⟨hb', hh', hl'⟩ := hR'
  have hbasis : b = b' := rref_unique (XG G) _ _ hb hb'
  have hhowell : hw = hw' := howell_unique (iotaDelta G) _ _ hh hh'
  subst hbasis
  subst hhowell
  have hlifts : l = l' := by
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hl
    obtain ⟨hlen', hget'⟩ := List.forall₂_iff_get.mp hl'
    apply List.ext_get (by rw [hlen, hlen'])
    intro i h1 h2
    have hi : i < b.length := by rw [← hlen]; exact h1
    obtain ⟨⟨u, hu, hue⟩, hpi, hred⟩ := hget i h1 hi
    obtain ⟨⟨u', hu', hue'⟩, hpi', hred'⟩ := hget' i h2 hi
    set x := b.get ⟨i, hi⟩ with hx
    rw [← hue, ← hue']
    rw [← hue] at hpi hred
    rw [← hue'] at hpi' hred'
    set δ := u' * u⁻¹ with hδ
    have hδG : δ ∈ G := G.mul_mem hu' (G.inv_mem hu)
    have hpiδ : piX (δ : Mat n) = 0 := by
      rw [hδ, pi_mul_D _ _ (hGD hu') (hGD (G.inv_mem hu)), pi_inv_D _ (hGD hu), hpi, hpi', add_self_bits]
    have hδΔ : δ ∈ DeltaG G := delta_of_pi_zero G hGD δ hδG hpiδ
    have hδDD := IsDD_of_delta G hGD δ hδΔ
    obtain ⟨k, s, M, hM, hD⟩ := diag_part (u : Mat n) ⟨u, hGD hu, rfl⟩
    rw [hpi] at hD
    have hDD : IsDD ((u : Mat n) * Xs x) := ⟨k, s, M, hM, hD⟩
    have hprod : (u' : Mat n) * Xs x = (δ : Mat n) * ((u : Mat n) * Xs x) := by
      rw [hδ, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((u⁻¹ : (Mat n)ˣ) : Mat n),
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hiota : iotaD ((u' : Mat n) * Xs x) = iotaD (δ : Mat n) + iotaD ((u : Mat n) * Xs x) := by
      rw [hprod]; exact (iota_mul hδDD hDD).2
    have hab : iotaD ((u' : Mat n) * Xs x) = iotaD ((u : Mat n) * Xs x) := by
      apply rem_unique (iotaDelta G) hw hh _ _ 0
      · rw [hiota, add_sub_cancel_right]
        exact Submodule.subset_span ⟨δ, hδΔ, rfl⟩
      · intro j hj; omega
      · intro p hp _; exact hred' p hp
      · intro p hp _; exact hred p hp
    have hu'DD : IsDD ((u' : Mat n) * Xs x) := by
      rw [hprod]; exact (iota_mul hδDD hDD).1
    have := iota_inj hu'DD hDD hab
    have h2 := congrArg (fun A => A * Xs x) this
    simp only [Matrix.mul_assoc, Xs_self, Matrix.mul_one] at h2
    exact h2.symm
  subst hlifts
  rfl

end P2M_P6

open P2M_P6

/-- arXiv:2610.06811v1, Proposition 6, p. 10 (uniqueness of the canonical representation).
Every DCP subgroup `G ≤ D_n` has a canonical representation (Definition 12), and two DCP
subgroups `G, G′ ≤ D_n` have the same canonical representation iff `G = G′`. -/
theorem solution {n : ℕ} :
    (∀ G : Subgroup (Mat n)ˣ, G ≤ DCPGroup n → ∃ R : CanonRep n, IsCanonRep G R) ∧
    ∀ (G G' : Subgroup (Mat n)ˣ), G ≤ DCPGroup n → G' ≤ DCPGroup n →
      ∀ R R' : CanonRep n, IsCanonRep G R → IsCanonRep G' R' → (R = R' ↔ G = G') :=
  ⟨fun G hGD => canon_exists G hGD, fun G G' hGD hGD' R R' hR hR' =>
    ⟨fun hRR => by
      subst hRR
      exact le_antisymm (canon_le G G' hGD hGD' R hR hR') (canon_le G' G hGD' hGD R hR' hR),
     fun hGG => by
      subst hGG
      exact canon_unique_same G hGD R R' hR hR'⟩⟩
