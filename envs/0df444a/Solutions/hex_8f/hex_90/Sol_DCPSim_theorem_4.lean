-- Prove2me | solution 1 for DCPSim.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:03:33.817725+00:00
-- url     : https://prove2.me/submissions/02b57fae-3145-4994-9d3f-7162e7796f5f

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

open DCPSim

namespace P2M_thm4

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

open Classical in
/-- Every 3PP state is a DCP state. -/
lemma three_to_dcp {n : ℕ} (ψ : Bits n → ℂ) (h3 : Is3PP ψ) : IsDCPState ψ := by
  obtain ⟨S, q, hne, hq, θ, hψ⟩ := h3
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀S : x₀ ∈ S := hx₀
  set K : ℂ := Complex.exp (θ * Complex.I) * ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ)
    with hKdef
  have hψval : ∀ y, ψ y = if y ∈ (S : Set (Bits n)) then K * w8 (q y) else 0 := by
    intro y
    rw [hψ, pp_apply]
  have hK : K ≠ 0 := by
    have hN : (0 : ℝ) < ((S : Set (Bits n)).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩)
    have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hN).ne'
    rw [hKdef]
    exact mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hs)
  have hψin : ∀ y ∈ S, ψ y = K * w8 (q y) := by
    intro y hy
    rw [hψval y, if_pos (show y ∈ (S : Set (Bits n)) from hy)]
  have hψout : ∀ y, y ∉ S → ψ y = 0 := by
    intro y hy
    rw [hψval y, if_neg (show y ∉ (S : Set (Bits n)) from hy)]
  have hψ0 : ψ ≠ 0 := by
    intro h
    have := hψin x₀ hx₀S
    rw [h, Pi.zero_apply] at this
    exact mul_ne_zero hK (w8_ne_zero _) this.symm
  have hunit : IsUnitVec ψ := by
    rw [IsUnitVec, hψ]
    exact vnorm_pp _ ⟨x₀, hx₀⟩ q θ
  refine ⟨hunit, ?_⟩
  have hfixφ : ∀ φ ∈ FixG (Dstab ψ), ∀ U : Mat n, IsDCP U → U.mulVec ψ = ψ → U.mulVec φ = φ := by
    intro φ hφ U hU hfix
    obtain ⟨u, hu, rfl⟩ := hU
    have hmem : u ∈ Dstab ψ := Subgroup.mem_inf.mpr ⟨hu, fun v hv => by
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact hfix⟩
    exact hφ (u : Mat n) ⟨u, hmem, rfl⟩
  have hψfix : ψ ∈ FixG (Dstab ψ) := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := hU
    exact (Subgroup.mem_inf.mp hu).2 ψ (Set.mem_singleton ψ)
  have hdirmem : ∀ y, y - x₀ ∈ S.direction ↔ y ∈ S := by
    intro y
    have := AffineSubspace.vsub_right_mem_direction_iff_mem hx₀S y
    rwa [vsub_eq_sub] at this
  have hle : FixG (Dstab ψ) ≤ Submodule.span ℂ {ψ} := by
    intro φ hφ
    -- `φ` vanishes off `S` (`Z`-type stabilizers)
    have hzero : ∀ y, y ∉ S → φ y = 0 := by
      intro y hy
      have hyV : y - x₀ ∉ S.direction := fun h => hy ((hdirmem y).mp h)
      obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyV inferInstance
      have hfV : ∀ v ∈ S.direction, f v = 0 := by
        intro v hv
        have : f v ∈ S.direction.map f := Submodule.mem_map_of_mem hv
        rwa [hf2, Submodule.mem_bot] at this
      set w : Bits n := fun i => f (eb i) with hw
      have hfw : ∀ v, f v = dot w v := fun v => dual_to_dot f v
      set U : Mat n := w8 (4 * bitCast (dot w x₀)) • Zs w with hU
      have hUdcp : IsDCP U := isDCP_w8_smul _ (isDCP_Zs w)
      have hUapp : ∀ (χ : Bits n → ℂ) (z : Bits n),
          U.mulVec χ z = w8 (4 * bitCast (dot w x₀)) * (w8 (4 * bitCast (dot w z)) * χ z) := by
        intro χ z
        rw [hU, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Zs, Matrix.mulVec_diagonal,
          neg_one_pow_w8]
      have hUψ : U.mulVec ψ = ψ := by
        funext z
        rw [hUapp]
        by_cases hz : z ∈ S
        · have h1 : dot w z = dot w x₀ := by
            have := hfV (z - x₀) ((hdirmem z).mpr hz)
            rw [hfw, dot_sub] at this
            exact sub_eq_zero.mp this
          rw [h1, ← mul_assoc, ← w8_add]
          have : (4 : ZMod 8) * bitCast (dot w x₀) + 4 * bitCast (dot w x₀) = 0 := by
            generalize dot w x₀ = t
            revert t
            decide
          rw [this, w8_zero, one_mul]
        · rw [hψout z hz, mul_zero, mul_zero]
      have h1 := congrFun (hfixφ φ hφ U hUdcp hUψ) y
      rw [hUapp, ← mul_assoc, ← w8_add] at h1
      have hne : dot w y ≠ dot w x₀ := by
        intro h
        apply hf1
        rw [hfw, dot_sub, h, sub_self]
      have h2 : (4 : ZMod 8) * bitCast (dot w x₀) + 4 * bitCast (dot w y) = 4 := by
        revert hne
        generalize dot w x₀ = a
        generalize dot w y = b
        revert a b
        decide
      rw [h2] at h1
      have h4 : w8 4 = -1 := by
        have := w8_four_bitCast 1
        rw [show (4 : ZMod 8) * bitCast (1 : ZMod 2) = 4 by decide] at this
        rw [this]
        simp [show (1 : ZMod 2).val = 1 from rfl]
      rw [h4] at h1
      have : (2 : ℂ) * φ y = 0 := by linear_combination -h1
      simpa using this
    -- phases along `S` (`X`-type stabilizers)
    have hq3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
    have hshift : ∀ v ∈ S.direction, ∀ y, φ (y + v) = w8 (dderiv v q y) * φ y := by
      intro v hv y
      obtain ⟨r, qv, hqv, hder⟩ := (theorem_A_2 (n := n) 3 (by norm_num) q hq3).1 v
      have hpar : IsParityPP 2 qv := ((theorem_A_1 (n := n) 2 (by norm_num)).1 qv).mp hqv
      have hD : DiagDCP (fun y => -dderiv v q y) := by
        have e : (fun y => -dderiv v q y) = fun y => -r + ((7 : ℕ) : ZMod 8) *
            (2 * (((qv y).val : ℕ) : ZMod 8)) := by
          funext y
          rw [hder y]
          have h7 : ((7 : ℕ) : ZMod 8) = -1 := by decide
          rw [h7]
          ring
        rw [e]
        exact diagDCP_add (diagDCP_const _) (diagDCP_nsmul 7 (diagDCP_par2 qv hpar))
      set U : Mat n := Matrix.diagonal (fun y => w8 (-dderiv v q y)) * Xs v with hU
      have hUdcp : IsDCP U := isDCP_mul hD (isDCP_Xs v)
      have hUapp : ∀ (χ : Bits n → ℂ) (z : Bits n), U.mulVec χ z = w8 (-dderiv v q z) * χ (z + v) := by
        intro χ z
        rw [hU, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Xs_mulVec]
      have hUψ : U.mulVec ψ = ψ := by
        funext z
        rw [hUapp]
        by_cases hz : z ∈ S
        · have hzv : z + v ∈ S := (mem_T_add S v hv z).mpr hz
          rw [hψin _ hzv, hψin _ hz, ← mul_assoc, mul_comm (w8 _) K, mul_assoc, ← w8_add]
          congr 2
          unfold dderiv
          ring
        · have hzv : z + v ∉ S := fun h => hz ((mem_T_add S v hv z).mp h)
          rw [hψout _ hzv, hψout _ hz, mul_zero]
      have h1 := congrFun (hfixφ φ hφ U hUdcp hUψ) y
      rw [hUapp] at h1
      rw [← h1, ← mul_assoc, ← w8_add, add_neg_cancel, w8_zero, one_mul]
    -- conclusion
    rw [Submodule.mem_span_singleton]
    refine ⟨φ x₀ / ψ x₀, ?_⟩
    have hψx₀ : ψ x₀ ≠ 0 := by
      rw [hψin x₀ hx₀S]
      exact mul_ne_zero hK (w8_ne_zero _)
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hy : y ∈ S
    · have hv : y - x₀ ∈ S.direction := (hdirmem y).mpr hy
      have h1 := hshift (y - x₀) hv x₀
      rw [show x₀ + (y - x₀) = y by abel] at h1
      rw [h1, hψin y hy, hψin x₀ hx₀S]
      unfold dderiv
      rw [show x₀ + (y - x₀) = y by abel]
      have hw : w8 (q y - q x₀) * w8 (q x₀) = w8 (q y) := by rw [← w8_add]; ring_nf
      rw [← hw, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hK (w8_ne_zero _))]
      ring
    · rw [hzero y hy, hψout y hy, mul_zero]
  have heq : FixG (Dstab ψ) = Submodule.span ℂ {ψ} :=
    le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hψfix)
  rw [heq, finrank_span_singleton hψ0]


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

open Classical in
/-- Every DCP state is a 3PP state. -/
lemma dcp_to_three {n : ℕ} (ψ : Bits n → ℂ) (hD : IsDCPState ψ) : Is3PP ψ := by
  obtain ⟨hunit, hrank⟩ := hD
  set G := Dstab ψ with hGdef
  have hG : G ≤ DCPGroup n := inf_le_left
  have hψ0 : ψ ≠ 0 := by
    intro h
    rw [IsUnitVec, h] at hunit
    simp [vnorm] at hunit
  have hψfix : ψ ∈ FixG G := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := hU
    exact (Subgroup.mem_inf.mp hu).2 ψ (Set.mem_singleton ψ)
  have hFix : FixG G = Submodule.span ℂ {ψ} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hψfix)
    rw [finrank_span_singleton hψ0, hrank]
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ0 (funext h)
  have hxSig : x ∈ SigmaDelta G := lemma_3 G hG ψ hψfix hx
  obtain ⟨ψx, hat, hsupp, -⟩ := lemma_5 G hG x hxSig
  have hψxspan : ψx ∈ Submodule.span ℂ {ψ} := hFix ▸ hat.1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hψxspan
  set F := XG G with hFdef
  have hsuppψ : ∀ y, ψ y ≠ 0 ↔ y - x ∈ F := by
    intro y
    have h1 : y ∈ supp ψx ↔ y - x ∈ F := by rw [hsupp]; exact Iff.rfl
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      have := hat.2.1
      rw [← hc, IsUnitVec] at this
      simp [vnorm] at this
    rw [← h1, supp, Set.mem_setOf_eq, ← hc, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h => mul_ne_zero hc0 h, fun h h' => h (by rw [h', mul_zero])⟩
  -- stabilizers give the phase relations
  have hnf : ∀ v ∈ F, ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ ∀ y, ψ (y + v) = w8 (-(k + 2 * ((phiSM s M y).val : ZMod 8))) * ψ y := by
    intro v hv
    obtain ⟨g, hgG, hgv⟩ := lift_exists G hG v hv
    obtain ⟨k, s, M, hM, hgnf⟩ := piX_spec (g : Mat n) ⟨g, hG hgG, rfl⟩
    rw [hgv] at hgnf
    have hfix : (g : Mat n).mulVec ψ = ψ := (Subgroup.mem_inf.mp hgG).2 ψ (Set.mem_singleton ψ)
    refine ⟨k, s, M, hM, fun y => ?_⟩
    have h1 := congrFun hfix y
    rw [hgnf, nfOp_mulVec k s M hM, I_pow_eq_w8, ← mul_assoc, ← w8_add] at h1
    rw [← h1, ← mul_assoc, ← w8_add, neg_add_cancel, w8_zero, one_mul]
  choose! kk ss MM hMM hrel using hnf
  set C : Bits n → Bits n → ZMod 8 := fun v y => -(kk v + 2 * ((phiSM (ss v) (MM v) y).val : ZMod 8))
    with hCdef
  have hCcliff : ∀ v, IsCliffordPP (C v) := by
    intro v
    have e : C v = fun y => -kk v + ((7 : ℕ) : ZMod 8) * (2 * ((phiSM (ss v) (MM v) y).val : ZMod 8)) := by
      funext y
      have h7 : ((7 : ℕ) : ZMod 8) = -1 := by decide
      rw [hCdef, h7]
      ring
    rw [e]
    exact cliff_add _ _ (cliff_zero _) (cliff_smul 7 _ (cliff_phiSM _ _))
  -- the phase function on `x + F`
  set P : Bits n → ZMod 8 := fun z => C (z - x) x with hPdef
  have hPψ : ∀ z, z - x ∈ F → ψ z = w8 (P z) * ψ x := by
    intro z hz
    have := hrel (z - x) hz x
    rwa [show x + (z - x) = z by abel] at this
  have hPrel : ∀ y, y - x ∈ F → ∀ v ∈ F, P (y + v) = P y + C v y := by
    intro y hy v hv
    have h1 := hrel v hv y
    have hyv : y + v - x ∈ F := by
      rw [show y + v - x = (y - x) + v by abel]
      exact F.add_mem hy hv
    rw [hPψ _ hyv, hPψ _ hy, ← mul_assoc, ← w8_add] at h1
    have := mul_right_cancel₀ hx h1
    rw [w8_inj this]
    ring
  -- a basis of `F`
  set r := Module.finrank (ZMod 2) F with hr
  set bF := Module.finBasis (ZMod 2) F with hbF
  set T : Bits r →ₗ[ZMod 2] Bits n := F.subtype ∘ₗ (bF.equivFun.symm : Bits r →ₗ[ZMod 2] F)
    with hTdef
  have hTapp : ∀ t : Bits r, T t = ∑ i, t i • (bF i : Bits n) := by
    intro t
    rw [hTdef, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.subtype_apply, Submodule.coe_sum]
    rfl
  have hTF : ∀ t, T t ∈ F := fun t => by rw [hTdef, LinearMap.comp_apply]; exact Submodule.coe_mem _
  have hTsurj : ∀ v ∈ F, ∃ t, T t = v := by
    intro v hv
    refine ⟨bF.equivFun ⟨v, hv⟩, ?_⟩
    rw [hTdef, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  have hTinj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    rw [hTdef, LinearMap.comp_apply, LinearMap.comp_apply] at hab
    exact bF.equivFun.symm.injective (Subtype.val_injective hab)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T hTinj
  have hLT : ∀ t, L (T t) = t := fun t => by
    have := congrArg (fun f => f t) hL
    simpa using this
  -- truncations
  set A : ℕ → Matrix (Fin n) (Fin r) (ZMod 2) := fun k => Matrix.of fun j i =>
    if i.val < k then (bF i : Bits n) j else 0 with hAdef
  have hAT : ∀ (k : ℕ) (t : Bits r), (A k).mulVec t = T (fun i => if i.val < k then t i else 0) := by
    intro k t
    rw [hTapp]
    funext j
    simp only [Matrix.mulVec, dotProduct, hAdef, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  -- integration along the basis
  have htel : ∀ k : ℕ, k ≤ r → ∀ t : Bits r,
      P (x + (A k).mulVec t) = P x + ∑ i : Fin r, (if i.val < k then
        bitCast (t i) * C (bF i : Bits n) ((A i.val).mulVec t + x) else 0) := by
    intro k
    induction k with
    | zero =>
        intro _ t
        have : (A 0).mulVec t = 0 := by
          funext j
          simp [Matrix.mulVec, dotProduct, hAdef]
        rw [this, add_zero]
        simp
    | succ k ih =>
        intro hk t
        set ik : Fin r := ⟨k, by omega⟩ with hik
        have hA : (A (k + 1)).mulVec t = (A k).mulVec t + t ik • (bF ik : Bits n) := by
          funext j
          simp only [Matrix.mulVec, dotProduct, hAdef, Matrix.of_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
          rw [if_pos (show ik.val < k + 1 by simp [hik]), if_neg (show ¬ ik.val < k by simp [hik])]
          have e : ∀ i ∈ Finset.univ.erase ik, (if i.val < k + 1 then (bF i : Bits n) j else 0) * t i =
              (if i.val < k then (bF i : Bits n) j else 0) * t i := by
            intro i hi
            have hne : i ≠ ik := Finset.ne_of_mem_erase hi
            have : i.val ≠ k := fun h => hne (Fin.ext (by simp [hik, h]))
            by_cases h1 : i.val < k
            · rw [if_pos (by omega), if_pos h1]
            · rw [if_neg (by omega), if_neg h1]
          rw [Finset.sum_congr rfl e]
          ring
        have hsplit : ∀ Φ : Fin r → ZMod 8, ∑ i : Fin r, (if i.val < k + 1 then Φ i else 0) =
            ∑ i : Fin r, (if i.val < k then Φ i else 0) + Φ ik := by
          intro Φ
          have e : ∀ i : Fin r, (if i.val < k + 1 then Φ i else 0) =
              (if i.val < k then Φ i else 0) + (if i = ik then Φ i else 0) := by
            intro i
            by_cases h1 : i.val < k
            · have hne : i ≠ ik := fun h => by rw [h] at h1; simp [hik] at h1
              rw [if_pos (by omega), if_pos h1, if_neg hne, add_zero]
            · by_cases h2 : i = ik
              · subst h2
                simp [hik]
              · have h3 : ¬ i.val < k + 1 := by
                  intro h
                  apply h2
                  apply Fin.ext
                  simp [hik]
                  omega
                rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
          simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hsplit, ← add_assoc, ← ih (by omega) t, hA, ← add_assoc]
        have hmem : x + (A k).mulVec t - x ∈ F := by
          rw [add_sub_cancel_left, hAT]
          exact hTF _
        rcases zmod2_cases (t ik) with h0 | h1
        · rw [h0, zero_smul, add_zero]
          have : (bitCast (0 : ZMod 2) : ZMod 8) = 0 := by decide
          simp [this]
        · rw [h1, one_smul, hPrel _ hmem _ (Submodule.coe_mem (bF ik))]
          have : (bitCast (1 : ZMod 2) : ZMod 8) = 1 := by decide
          rw [this, one_mul, add_comm ((A ik.val).mulVec t) x]
  set Q : Bits r → ZMod 8 := fun t => P (x + T t) with hQdef
  have hQ : ∀ t, Q t = P x + ∑ i : Fin r, bitCast (t i) * C (bF i : Bits n) ((A i.val).mulVec t + x) := by
    intro t
    have h := htel r le_rfl t
    have hT : (A r).mulVec t = T t := by
      rw [hAT]
      congr 1
      funext i
      rw [if_pos i.isLt]
    rw [hT] at h
    rw [hQdef]
    simp only []
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos i.isLt]
  have hQ3 : P3 Q := by
    have e : Q = fun t => P x + ∑ i : Fin r, bitCast (t i) * C (bF i : Bits n) ((A i.val).mulVec t + x) :=
      funext hQ
    rw [e]
    exact P3_add (P3_zero _) (P3_sum _ _ fun i _ => cliff_bit_P3 _ (hCcliff _) _ _ i)
  -- extension to all of `𝔽₂ⁿ`
  set Lm : Matrix (Fin r) (Fin n) (ZMod 2) := LinearMap.toMatrix' L with hLm
  set q : Bits n → ZMod 8 := fun y => Q (Lm.mulVec y + Lm.mulVec x) with hqdef
  have hq3 : IsThirdOrderPP q := by
    have hQk : IsPhasePolyK 3 Q := ((theorem_A_1 (n := r) 3 (by norm_num)).1 Q).mpr hQ3
    have h := corollary_A_1 3 (by norm_num) Q hQk Lm (Lm.mulVec x)
    exact ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp h
  have hqP : ∀ y, y - x ∈ F → q y = P y := by
    intro y hy
    obtain ⟨t₀, ht₀⟩ := hTsurj _ hy
    have hL1 : Lm.mulVec y + Lm.mulVec x = t₀ := by
      rw [hLm, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← map_add]
      have : y + x = y - x := by
        have hx' : -x = x := neg_eq_of_add_eq_zero_left (add_self_bits x)
        rw [sub_eq_add_neg, hx']
      rw [this, ← ht₀, hLT]
    rw [hqdef]
    simp only []
    rw [hL1, hQdef]
    simp only []
    rw [ht₀, show x + (y - x) = y by abel]
  -- the state
  set S : AffineSubspace (ZMod 2) (Bits n) := AffineSubspace.mk' x F with hSdef
  have hmemS : ∀ y, y ∈ (S : Set (Bits n)) ↔ y - x ∈ F := by
    intro y
    rw [SetLike.mem_coe, hSdef, AffineSubspace.mem_mk', vsub_eq_sub]
  have hSne : (S : Set (Bits n)).Nonempty := ⟨x, (hmemS x).mpr (by rw [sub_self]; exact F.zero_mem)⟩
  set θ : ℝ := Complex.arg (ψ x) with hθ
  set ψ' : Bits n → ℂ := Complex.exp (θ * Complex.I) • ppVec (S : Set (Bits n)) q with hψ'
  have hN : (0 : ℝ) < Real.sqrt ((S : Set (Bits n)).ncard : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hSne))
  set lam : ℝ := ‖ψ x‖ * Real.sqrt ((S : Set (Bits n)).ncard : ℝ) with hlam
  have hlampos : 0 < lam := mul_pos (norm_pos_iff.mpr hx) hN
  have hψeq : ψ = (lam : ℂ) • ψ' := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, hψ', pp_apply]
    by_cases hy : y ∈ (S : Set (Bits n))
    · have hy' := (hmemS y).mp hy
      rw [if_pos hy, hPψ y hy', ← hqP y hy', hlam]
      have hpolar : ψ x = (‖ψ x‖ : ℂ) * Complex.exp (θ * Complex.I) := by
        rw [hθ]
        exact (Complex.norm_mul_exp_arg_mul_I (ψ x)).symm
      conv_lhs => rw [hpolar]
      have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      push_cast
      field_simp
    · have hy' : ψ y = 0 := by
        by_contra h
        exact hy ((hmemS y).mpr ((hsuppψ y).mp h))
      rw [if_neg hy, hy', mul_zero]
  have hlam1 : lam = 1 := by
    have h1 := hunit
    rw [IsUnitVec, hψeq, vnorm_smul, hψ', vnorm_pp _ hSne q θ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hlampos.le] at h1
    exact h1
  refine ⟨S, q, hSne, hq3, θ, ?_⟩
  rw [hψeq, hlam1, Complex.ofReal_one, one_smul]

end P2M_thm4

open P2M_thm4

/-- arXiv:2610.06811v1, Theorem 4, p. 13. A state `ψ` is a DCP state iff it is a 3PP state. -/
theorem solution {n : ℕ} (ψ : Bits n → ℂ) : IsDCPState ψ ↔ Is3PP ψ 
:=
  ⟨dcp_to_three ψ, three_to_dcp ψ⟩

