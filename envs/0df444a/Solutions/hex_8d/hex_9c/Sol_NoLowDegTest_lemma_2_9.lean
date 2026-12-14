-- Prove2me | solution 1 for NoLowDegTest.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:40:14.991481+00:00
-- url     : https://prove2.me/submissions/71d40c9a-55e5-4c39-80fb-7ef75e305fa8

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_8d9cdb66

lemma omegaPow_eq_std (q : ℕ) [NeZero q] (a : ZMod q) : omegaPow q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold omegaPow
  congr 1
  ring

lemma omegaPow_zero (q : ℕ) [NeZero q] : omegaPow q 0 = 1 := by
  rw [omegaPow_eq_std, AddChar.map_zero_eq_one]

lemma omegaPow_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    omegaPow q (a + b) = omegaPow q a * omegaPow q b := by
  simp only [omegaPow_eq_std, AddChar.map_add_eq_mul]

lemma omegaPow_sum (q : ℕ) [NeZero q] {α : Type*} (s : Finset α) (f : α → ZMod q) :
    omegaPow q (∑ j ∈ s, f j) = ∏ j ∈ s, omegaPow q (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma omegaPow_eq_one (q : ℕ) [NeZero q] (a : ZMod q) (h : omegaPow q a = 1) : a = 0 := by
  rw [omegaPow_eq_std, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h
  exact ZMod.injective_stdAddChar h

open Classical in
lemma char_sum {ι : Type*} [Fintype ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) [Fintype V] (ψ : (ι → ZMod q) →ₗ[ZMod q] ZMod q) :
    ∑ v : V, omegaPow q (ψ v) = if ∀ v ∈ V, ψ v = 0 then (Nat.card V : ℂ) else 0 := by
  split_ifs with h
  · have h1 : ∀ v : V, omegaPow q (ψ v) = 1 := fun v => by rw [h v v.2, omegaPow_zero]
    simp [h1, Nat.card_eq_fintype_card]
  · push Not at h
    obtain ⟨w, hwV, hw⟩ := h
    set S := ∑ v : V, omegaPow q (ψ v) with hSdef
    have hS : S = S * omegaPow q (ψ w) := by
      have h2 := Equiv.sum_comp (Equiv.addRight (⟨w, hwV⟩ : V)) (fun v : V => omegaPow q (ψ v))
      calc S = ∑ v : V, omegaPow q (ψ ((Equiv.addRight (⟨w, hwV⟩ : V)) v)) := by
            rw [hSdef]; exact h2.symm
        _ = ∑ v : V, omegaPow q (ψ v) * omegaPow q (ψ w) := by
            apply Finset.sum_congr rfl
            intro v _
            simp only [Equiv.coe_addRight, Submodule.coe_add, map_add, omegaPow_add]
        _ = S * omegaPow q (ψ w) := by rw [hSdef, Finset.sum_mul]
    have hne : omegaPow q (ψ w) ≠ 1 := fun h3 => hw (omegaPow_eq_one q _ h3)
    have h4 : S * (omegaPow q (ψ w) - 1) = 0 := by rw [mul_sub, ← hS, mul_one, sub_self]
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd (sub_eq_zero.mp h5) hne

end P2M_8d9cdb66

open P2M_8d9cdb66 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q))
    (hM : IsGenMatrix M V) (t : ℕ) (σ : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    dephase V t σ = ∑ s : Fin ℓ → ZMod q, synProj M t s * σ * synProj M t s := by
  classical
  ext a b
  have hR : (∑ s : Fin ℓ → ZMod q, synProj M t s * σ * synProj M t s) a b =
      if M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ errVec b then σ a b else 0 := by
    rw [Matrix.sum_apply]
    simp only [synProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Finset.sum_eq_single (M *ᵥ (errVec a : ι → ZMod q))]
    · by_cases h : M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ errVec b
      · rw [if_pos rfl, if_pos h.symm, if_pos h]; ring
      · rw [if_pos rfl, if_neg (Ne.symm h), if_neg h]; ring
    · intro s _ hs; rw [if_neg (Ne.symm hs)]; ring
    · simp
  rw [hR]
  let ψ : (ι → ZMod q) →ₗ[ZMod q] ZMod q :=
    (∑ j, LinearMap.proj (a j)) - (∑ j, LinearMap.proj (b j))
  have hψ : ∀ v : ι → ZMod q, ψ v = ∑ j, v (a j) - ∑ j, v (b j) := by
    intro v; simp [ψ]
  have hMe : ∀ (c : Fin t → ι) (i : Fin ℓ), (M *ᵥ (errVec c : ι → ZMod q)) i = ∑ j, M i (c j) := by
    intro c i
    simp [errVec, Matrix.mulVec_sum, Matrix.mulVec_single, Finset.sum_apply]
  have hcond : (∀ v ∈ V, ψ v = 0) ↔ M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ errVec b := by
    constructor
    · intro h
      funext i
      have h1 := h (M i) (hM ▸ Submodule.subset_span ⟨i, rfl⟩)
      rw [hψ, sub_eq_zero] at h1
      rw [hMe, hMe]; exact h1
    · intro h v hv
      rw [← hM] at hv
      have hle : Submodule.span (ZMod q) (Set.range M) ≤ LinearMap.ker ψ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hψ, sub_eq_zero, ← hMe, ← hMe, h]
      exact hle hv
  have hterm : ∀ v : ι → ZMod q, (∏ j, omegaPow q (v (a j))) * σ a b *
      (∏ j, omegaPow q (-v (b j))) = σ a b * omegaPow q (ψ v) := by
    intro v
    rw [hψ, sub_eq_add_neg, omegaPow_add, ← Finset.sum_neg_distrib, omegaPow_sum, omegaPow_sum]
    ring
  unfold dephase
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Zt, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.neg_apply, hterm]
  rw [← Finset.mul_sum, char_sum V ψ]
  have hpos : (Nat.card V : ℂ) ≠ 0 := by
    have : 0 < Nat.card V := Nat.card_pos
    exact_mod_cast this.ne'
  by_cases h : ∀ v ∈ V, ψ v = 0
  · rw [if_pos h, if_pos (hcond.mp h), smul_eq_mul]
    field_simp
  · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
    simp
