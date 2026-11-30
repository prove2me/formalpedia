-- Prove2me | solution 1 for BddExp3SUM.section_2_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:42:24.124217+00:00
-- url     : https://prove2.me/submissions/c2c82313-caea-4506-8159-a1c67c9c9ea4

import Mathlib.Data.ZMod.Basic
import Definitions.hex_92.hex_9c.Def_BddExp3SUM_Profiles

open BddExp3SUM

theorem solution (M : ℕ) (hM : 2 ≤ M) :
    (∀ m : ℕ, m ∣ M → ∃ f : ZMod m →+ ZMod M, Function.Injective f ∧
      ∀ y : ZMod m, f y = ((M / m * y.val : ℕ) : ZMod M)) ∧
    ∀ x : Instance M,
      (∀ a a' : Fin x.r → ℕ, (∀ j, a j < x.m j) → (∀ j, a' j < x.m j) →
        (fun j => ((M / x.m j * a j : ℕ) : ZMod M)) =
          (fun j => ((M / x.m j * a' j : ℕ) : ZMod M)) → a = a') ∧
      ∀ a₁ a₂ a₃ : Fin x.r → ℕ,
        x.ZeroSum a₁ a₂ a₃ ↔
          (fun j : Fin x.r => ((M / x.m j * a₁ j : ℕ) : ZMod M)) +
          (fun j : Fin x.r => ((M / x.m j * a₂ j : ℕ) : ZMod M)) +
          (fun j : Fin x.r => ((M / x.m j * a₃ j : ℕ) : ZMod M)) = 0 := by
  have hMpos : 0 < M := by omega
  have hMne : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hmpos (m : ℕ) (hm : m ∣ M) : 0 < m := Nat.pos_of_dvd_of_pos hm hMpos
  have hproduct (m : ℕ) (hm : m ∣ M) : M / m * m = M := Nat.div_mul_cancel hm
  have hkpos (m : ℕ) (hm : m ∣ M) : 0 < M / m := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := hproduct m hm
    rw [hz, zero_mul] at he
    exact (Nat.ne_of_gt hMpos) he.symm
  have injectResidues (m : ℕ) (hm : m ∣ M) (a b : ℕ)
      (ha : a < m) (hb : b < m)
      (h : ((M / m * a : ℕ) : ZMod M) = ((M / m * b : ℕ) : ZMod M)) : a = b := by
    have hlt (c : ℕ) (hc : c < m) : M / m * c < M := by
      calc
        _ < M / m * m := Nat.mul_lt_mul_of_pos_left hc (hkpos m hm)
        _ = M := hproduct m hm
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha),
      Nat.mod_eq_of_lt (hlt b hb)] at hv
    exact Nat.eq_of_mul_eq_mul_left (hkpos m hm) hv
  refine ⟨?_, ?_⟩
  · intro m hm
    have : NeZero m := ⟨Nat.ne_of_gt (hmpos m hm)⟩
    let f : ℤ →+ ZMod M :=
      { toFun := fun z => ((M / m : ℕ) : ZMod M) * (z : ZMod M)
        map_zero' := by simp
        map_add' := fun a b => by simp [mul_add] }
    have hf : f m = 0 := by
      change ((M / m : ℕ) : ZMod M) * ((m : ℤ) : ZMod M) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, hproduct m hm, ZMod.natCast_self]
    have hscale (y : ZMod m) :
        ZMod.lift m ⟨f, hf⟩ y = ((M / m * y.val : ℕ) : ZMod M) := by
      have hcast : (((y.val : ℕ) : ℤ) : ZMod m) = y := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      calc
        _ = ZMod.lift m ⟨f, hf⟩ (((y.val : ℕ) : ℤ) : ZMod m) :=
          congrArg (ZMod.lift m ⟨f, hf⟩) hcast.symm
        _ = _ := by rw [ZMod.lift_coe]; simp [f]
    refine ⟨ZMod.lift m ⟨f, hf⟩, ?_, hscale⟩
    intro a b hab
    rw [hscale, hscale] at hab
    exact ZMod.val_injective m (injectResidues m hm a.val b.val
      (ZMod.val_lt a) (ZMod.val_lt b) hab)
  · intro x
    refine ⟨?_, ?_⟩
    · intro a a' ha ha' he
      funext j
      exact injectResidues (x.m j) (x.m_dvd j) (a j) (a' j) (ha j) (ha' j)
        (congrFun he j)
    · intro a₁ a₂ a₃
      have hcoord (j : Fin x.r) :
          ((M / x.m j * a₁ j : ℕ) : ZMod M) +
            ((M / x.m j * a₂ j : ℕ) : ZMod M) +
            ((M / x.m j * a₃ j : ℕ) : ZMod M) = 0 ↔
          (a₁ j + a₂ j + a₃ j) % x.m j = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.mul_add, ← Nat.mul_add,
          ZMod.natCast_eq_zero_iff, ← Nat.dvd_iff_mod_eq_zero]
        let q := a₁ j + a₂ j + a₃ j
        let m := x.m j
        have hd := x.m_dvd j
        change M ∣ (M / m) * q ↔ m ∣ q
        calc
          M ∣ (M / m) * q ↔ (M / m * m) ∣ (M / m) * q := by rw [hproduct m hd]
          _ ↔ m ∣ q := Nat.mul_dvd_mul_iff_left (hkpos m hd)
      constructor
      · intro h
        funext j
        exact (hcoord j).2 (h j)
      · intro h j
        exact (hcoord j).1 (congrFun h j)


