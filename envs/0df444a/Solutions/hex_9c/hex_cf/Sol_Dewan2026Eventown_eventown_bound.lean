-- Prove2me | solution 1 for Dewan2026Eventown.eventown_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:05:33.692477+00:00
-- url     : https://prove2.me/submissions/6973ebbd-566e-467c-9d07-1e69bb2e3781

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib
open Dewan2026Eventown

open Finset

theorem solution {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsEventown F) :
    F.card ≤ 2 ^ (n / 2) := by
  classical
  let v : Finset (Fin n) → (Fin n → ZMod 2) := fun A i => if i ∈ A then 1 else 0
  have hdot : ∀ A B, v A ⬝ᵥ v B = ((A ∩ B).card : ZMod 2) := by
    intro A B
    have h : ∀ i, v A i * v B i = if i ∈ A ∩ B then 1 else 0 := by
      intro i; by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [v, ha, hb]
    simp only [dotProduct, h, Finset.sum_boole]
    congr 2
    ext i; simp
  have hzero : ∀ A ∈ F, ∀ B ∈ F, v A ⬝ᵥ v B = 0 := by
    intro A hA B hB; rw [hdot]; exact ZMod.natCast_eq_zero_iff_even.mpr (hF A hA B hB)
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (v '' (F : Set (Finset (Fin n))))
  have h1 : ∀ a ∈ F, W ≤ LinearMap.ker (dotProductEquiv (ZMod 2) (Fin n) (v a)) := by
    intro a ha
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotProductEquiv_apply_apply]
    exact hzero a ha b hb
  have h2 : ∀ u ∈ W, W ≤ LinearMap.ker (dotProductEquiv (ZMod 2) (Fin n) u) := by
    intro u hu
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotProductEquiv_apply_apply]
    rw [dotProduct_comm]
    have := h1 a ha hu
    simpa using this
  have hmap : W.map (dotProductEquiv (ZMod 2) (Fin n)).toLinearMap ≤ W.dualAnnihilator := by
    rintro φ ⟨w, hw, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    have := h2 u hu hw
    simp only [LinearMap.mem_ker, dotProductEquiv_apply_apply] at this
    simp only [LinearEquiv.coe_coe, dotProductEquiv_apply_apply]
    rw [dotProduct_comm]; exact this
  have hdim : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W.dualAnnihilator := by
    have := Submodule.finrank_mono hmap
    rwa [LinearEquiv.finrank_map_eq] at this
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at hsum
  have hW2 : Module.finrank (ZMod 2) W ≤ n / 2 := by omega
  have hinj : ∀ A ∈ F, ∀ B ∈ F, v A = v B → A = B := by
    intro A _ B _ h
    ext i
    have := congrFun h i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [v]
  let f : F → W := fun A => ⟨v A.1, Submodule.subset_span ⟨A.1, A.2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro A B h
    exact Subtype.ext (hinj A.1 A.2 B.1 B.2 (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by norm_num) hW2)


