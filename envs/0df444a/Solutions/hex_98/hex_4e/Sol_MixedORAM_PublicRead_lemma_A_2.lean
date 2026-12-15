-- Prove2me | solution 1 for MixedORAM.PublicRead.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:44:56.916195+00:00
-- url     : https://prove2.me/submissions/cd856c6c-b98b-4688-a389-3211aa8a2f9e

import Mathlib
import Definitions.hex_eb.hex_ea.Def_MixedORAM_PublicRead_RandomAccessCode

set_option autoImplicit false

open Finset MixedORAM.PublicRead

open Finset

lemma sum_ite_const_one {V : Type} [Fintype V] [DecidableEq V] (a : V) (c : ℝ) :
    ∑ v : V, (if v = a then c else 1) = c + (Fintype.card V - 1) := by
  have : ∀ v : V, (if v = a then c else 1) = 1 + (if v = a then c - 1 else 0) := by
    intro v; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

lemma core_count {k : ℕ} {V M : Type} [Fintype V] [DecidableEq V] [Fintype M]
    (w β : ℕ) (hV : Fintype.card V = 2 ^ w) (hM : Fintype.card M = 2 ^ β)
    (E : (Fin k → V) → M) (g : M → Fin k → V) :
    (w : ℝ) * ∑ X : Fin k → V, ((univ.filter fun j => g (E X) j = X j).card : ℝ) ≤
      ((β : ℝ) + k) * (2 ^ w : ℝ) ^ k := by
  set q : ℝ := (2 : ℝ) ^ w with hq
  have hq1 : (1 : ℝ) ≤ q := one_le_pow₀ (by norm_num)
  -- product formula
  have hprod : ∀ (m : M) (X : Fin k → V),
      ∏ j, (if X j = g m j then q else 1) =
        q ^ (univ.filter fun j => g m j = X j).card := by
    intro m X
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext j; simp [eq_comm]
  have hsum_m : ∀ m : M, ∑ X : Fin k → V, q ^ (univ.filter fun j => g m j = X j).card ≤
      (2 * q) ^ k := by
    intro m
    have : ∑ X : Fin k → V, q ^ (univ.filter fun j => g m j = X j).card =
        ∏ j : Fin k, ∑ v : V, (if v = g m j then q else 1) := by
      rw [Fintype.prod_sum]; exact Finset.sum_congr rfl (fun X _ => (hprod m X).symm)
    rw [this]
    calc ∏ j : Fin k, ∑ v : V, (if v = g m j then q else 1)
        = ∏ _j : Fin k, (q + (q - 1)) := by
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [sum_ite_const_one, hV]; push_cast; ring
      _ ≤ ∏ _j : Fin k, (2 * q) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro _ _; linarith
      _ = (2 * q) ^ k := by simp
  set a : (Fin k → V) → ℕ := fun X => (univ.filter fun j => g (E X) j = X j).card with ha
  have htot : ∑ X : Fin k → V, q ^ a X ≤ (2 : ℝ) ^ β * (2 * q) ^ k := by
    calc ∑ X : Fin k → V, q ^ a X ≤ ∑ X : Fin k → V, ∑ m : M,
          q ^ (univ.filter fun j => g m j = X j).card := by
          apply Finset.sum_le_sum; intro X _
          exact Finset.single_le_sum (f := fun m => q ^ (univ.filter fun j => g m j = X j).card)
            (fun m _ => by positivity) (Finset.mem_univ (E X))
      _ = ∑ m : M, ∑ X : Fin k → V, q ^ (univ.filter fun j => g m j = X j).card :=
          Finset.sum_comm
      _ ≤ ∑ _m : M, (2 * q) ^ k := Finset.sum_le_sum (fun m _ => hsum_m m)
      _ = (2 : ℝ) ^ β * (2 * q) ^ k := by
          simp [Finset.sum_const, Finset.card_univ, hM]
  -- exponential trick
  set L := Real.log 2 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  have hexp : ∀ n : ℕ, Real.exp (n * L) = (2 : ℝ) ^ n := by
    intro n; rw [Real.exp_nat_mul, hL, Real.exp_log (by norm_num)]
  have hcardX : (Fintype.card (Fin k → V) : ℝ) = q ^ k := by
    simp [hV, hq]
  have key : ∀ X : Fin k → V, ((w * a X : ℕ) : ℝ) * L - ((β + k : ℕ) : ℝ) * L + 1 ≤
      q ^ a X / (2 : ℝ) ^ (β + k) := by
    intro X
    have := Real.add_one_le_exp (((w * a X : ℕ) : ℝ) * L - ((β + k : ℕ) : ℝ) * L)
    rw [Real.exp_sub, hexp, hexp] at this
    rw [hq, ← pow_mul]; exact this
  have hs := Finset.sum_le_sum (fun X (_ : X ∈ (univ : Finset (Fin k → V))) => key X)
  rw [← Finset.sum_div] at hs
  have hb : (∑ X : Fin k → V, q ^ a X) / (2 : ℝ) ^ (β + k) ≤ q ^ k := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (2 : ℝ) ^ β * (2 * q) ^ k := htot
      _ = q ^ k * 2 ^ (β + k) := by rw [mul_pow, pow_add]; ring
  have hs2 := hs.trans hb
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs2
  rw [hcardX] at hs2
  have : (∑ X : Fin k → V, ((w * a X : ℕ) : ℝ) * L) = (w : ℝ) * (∑ X, (a X : ℝ)) * L := by
    rw [← Finset.sum_mul, Finset.mul_sum]; push_cast; rfl
  rw [this] at hs2
  have h3 : ((w : ℝ) * (∑ X, (a X : ℝ)) - ((β : ℝ) + k) * q ^ k) * L ≤ 0 := by
    push_cast at hs2; nlinarith
  have h4 := nonpos_of_mul_nonpos_left h3 hLpos
  simp only [ha] at h4 ⊢
  linarith

lemma inner_eq {ζ : Type} (k w β : ℕ) [NeZero k]
    (enc : (Fin k → BitVec w) → ζ → BitVec β) (dec : BitVec β → ζ → Fin k → BitVec w) (z : ζ) :
    ((PMF.uniformOfFintype (Fin k → BitVec w)).bind fun X =>
      (PMF.uniformOfFintype (Fin k)).map fun J => decide (dec (enc X z) z J = X J)) true
     = ((Fintype.card (Fin k → BitVec w) : ENNReal))⁻¹ * (k : ENNReal)⁻¹ *
       ((∑ X : Fin k → BitVec w, ((univ.filter fun j => dec (enc X z) z j = X j).card : ℕ) : ENNReal)) := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [mul_assoc]; congr 1
  rw [Finset.card_filter]; push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  by_cases h : dec (enc X z) z J = X J <;> simp [h]

lemma inner_le {ζ : Type} (k w β : ℕ) [NeZero k] (hw : 0 < w)
    (enc : (Fin k → BitVec w) → ζ → BitVec β) (dec : BitVec β → ζ → Fin k → BitVec w) (z : ζ) :
    ((PMF.uniformOfFintype (Fin k → BitVec w)).bind fun X =>
      (PMF.uniformOfFintype (Fin k)).map fun J => decide (dec (enc X z) z J = X J)) true
     ≤ ENNReal.ofReal ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) := by
  rw [inner_eq]
  have hV : Fintype.card (BitVec w) = 2 ^ w := by
    rw [Fintype.card_congr (FinEnum.equiv (α := BitVec w)), Fintype.card_fin]; rfl
  have hM : Fintype.card (BitVec β) = 2 ^ β := by
    rw [Fintype.card_congr (FinEnum.equiv (α := BitVec β)), Fintype.card_fin]; rfl
  have hcore := core_count (k := k) w β hV hM (fun X => enc X z) (fun m => dec m z)
  set C : ℕ := ∑ X : Fin k → BitVec w, (univ.filter fun j => dec (enc X z) z j = X j).card with hC
  have hQ : Fintype.card (Fin k → BitVec w) = (2 ^ w) ^ k := by
    simp [hV]
  rw [hQ, show ((∑ X : Fin k → BitVec w,
      ((univ.filter fun j => dec (enc X z) z j = X j).card : ℕ) : ENNReal)) = ((C : ℕ) : ENNReal) by
      rw [hC]; push_cast; rfl]
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hcore' : (w : ℝ) * (C : ℝ) ≤ ((β : ℝ) + k) * (2 ^ w : ℝ) ^ k := by
    rw [hC]; push_cast; exact hcore
  have hQpos : (0 : ℝ) < (2 ^ w : ℝ) ^ k := by positivity
  have hreal : (C : ℝ) / ((2 ^ w : ℝ) ^ k * k) ≤ (β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) * ((2 ^ w : ℝ) ^ k * k) =
        ((β : ℝ) + k) * (2 ^ w : ℝ) ^ k / w := by
      field_simp
    rw [this, le_div_iff₀ hwr]; linarith
  calc (((2 ^ w) ^ k : ℕ) : ENNReal)⁻¹ * (k : ENNReal)⁻¹ * ((C : ℕ) : ENNReal)
      = ENNReal.ofReal ((C : ℝ) / ((2 ^ w : ℝ) ^ k * k)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
        rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          show ((2 : ℝ) ^ w) ^ k = (((2 ^ w) ^ k : ℕ) : ℝ) by push_cast; rfl,
          ENNReal.ofReal_natCast, div_eq_mul_inv,
          ENNReal.mul_inv (by left; exact_mod_cast (by positivity : (2 ^ w) ^ k ≠ 0))
            (by left; simp)]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

theorem solution {ζ : Type} (k w β : ℕ) [NeZero k] (hw : 0 < w) (μ : PMF ζ)
    (enc : (Fin k → BitVec w) → ζ → BitVec β) (dec : BitVec β → ζ → Fin k → BitVec w) :
    raeSuccess k w β μ enc dec ≤ ENNReal.ofReal ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) ∧
      ((β : ℝ) ≤ (k : ℝ) * w / 16 → 4 ≤ w →
        raeSuccess k w β μ enc dec ≤ ENNReal.ofReal (5 / 16)) := by
  have main : raeSuccess k w β μ enc dec ≤
      ENNReal.ofReal ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) := by
    unfold raeSuccess
    rw [PMF.bind_apply]
    calc ∑' z, μ z * _ ≤ ∑' z, μ z * ENNReal.ofReal ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) :=
          ENNReal.tsum_le_tsum (fun z => mul_le_mul_right (inner_le k w β hw enc dec z) _)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine ⟨main, fun hβ hw4 => main.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hw4' : (4 : ℝ) ≤ w := by exact_mod_cast hw4
  have hwr : (0 : ℝ) < w := by linarith
  have h1 : (β : ℝ) / ((k : ℝ) * w) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (w : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hw4'
  linarith
