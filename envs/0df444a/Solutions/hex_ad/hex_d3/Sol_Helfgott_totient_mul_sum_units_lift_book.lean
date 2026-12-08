-- Prove2me | solution 1 for Helfgott.totient_mul_sum_units_lift_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T09:59:59.446502+00:00
-- url     : https://prove2.me/submissions/b9e37214-6c76-49c8-b808-49d313531902

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_08.hex_18.Thm_Helfgott_totient_mul_sum_units_book
import Theorems.hex_bf.hex_e0.Thm_Helfgott_norm_sq_gaussSum_book

open MeasureTheory Set Finset Complex
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

/-- `(χ↑q)(b) = [(b, q) = 1] χ(b)` for `χ` mod `d ∣ q`. -/
theorem changeLevel_apply_natCast {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d)
    (b : ℕ) :
    DirichletCharacter.changeLevel h χ (b : ZMod q) = if Nat.Coprime b q then χ (b : ZMod d) else 0 := by
  split_ifs with hb
  · have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime b hb)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] at this
    exact this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]

end Helfgott

open Helfgott MeasureTheory Set Finset Complex

theorem solution {q L : ℕ} [NeZero q] [NeZero L] (hqL : q ∣ L) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) (β : ℝ) :
    (q.totient : ℝ) * ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖expSum a (((((b.val : ℝ) / (q : ℝ) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 =
      ∑ Ψ : DirichletCharacter ℂ L,
        (if Ψ.conductor ∣ q then wq q Ψ.conductor else 0) * ‖Schar Ψ⁻¹ a β‖ ^ 2 := by
  classical
  have hcopq : ∀ n, a n ≠ 0 → Nat.Coprime n q := fun n hn => (hcop n hn).coprime_dvd_right hqL
  rw [totient_mul_sum_units_book ha hcopq]
  have himg : (Finset.univ : Finset (DirichletCharacter ℂ q)).image (DirichletCharacter.changeLevel hqL) =
      Finset.univ.filter (fun Ψ : DirichletCharacter ℂ L => Ψ.conductor ∣ q) := by
    ext Ψ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨ψ, rfl⟩
      rw [DirichletCharacter.conductor_changeLevel]
      exact DirichletCharacter.conductor_dvd_level ψ
    · intro h
      have hm := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd Ψ hqL).2 h
      rw [DirichletCharacter.mem_conductorSet_iff] at hm
      obtain ⟨_, ψ, hψ⟩ := hm
      exact ⟨ψ, hψ.symm⟩
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← himg,
    Finset.sum_image (fun ψ₁ _ ψ₂ _ h => DirichletCharacter.changeLevel_injective hqL h)]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  have hS : Schar (DirichletCharacter.changeLevel hqL ψ)⁻¹ a β = Schar ψ⁻¹ a β := by
    unfold Schar
    refine tsum_congr fun n => ?_
    by_cases han : a n = 0
    · simp [han]
    rw [← map_inv, changeLevel_apply_natCast, ite_eq_left (hcop n han)]
  rw [DirichletCharacter.conductor_changeLevel, norm_sq_gaussSum_book, hS, wq]
