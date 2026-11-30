-- Prove2me | solution 1 for Montgomery.abs_load_le_of_move
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:31:01.763596+00:00
-- url     : https://prove2.me/submissions/f152a3a8-6925-4ad1-b592-fbbeddd9d71d

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Theorems.hex_5c.hex_45.Thm_Montgomery_ind_nonneg
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos
public import Theorems.hex_fb.hex_f7.Thm_Montgomery_load_comm


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {w : V} {zw : V → ℝ} {Ww : Finset V}
    (hWw : ∀ y ∈ Ww, part y = part w) {ψ : Finset V → ℝ}
    (h2 : ∀ p q, G.Adj p q → (p ∉ Ww ∧ p ≠ w ∧ q ∉ Ww ∧ q ≠ w) ∨
      (¬ G.Adj w p ∧ ¬ G.Adj w q) → load r G ψ p q = 0)
    (h3 : ∀ u x, G.Adj u x → u ∈ Ww → G.Adj w x → |load r G ψ u x| ≤ 2 * |zw x| / #Ww)
    {p q : V} (hpq : G.Adj p q) (hpw : p ≠ w) (hqw : q ≠ w) :
    |load r G ψ p q| ≤ ind (p ∈ Ww ∧ G.Adj w q) * (2 * |zw q| / #Ww) +
      ind (q ∈ Ww ∧ G.Adj w p) * (2 * |zw p| / #Ww) := by
  have t1 : 0 ≤ ind (p ∈ Ww ∧ G.Adj w q) * (2 * |zw q| / #Ww) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  have t2 : 0 ≤ ind (q ∈ Ww ∧ G.Adj w p) * (2 * |zw p| / #Ww) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  by_cases c1 : p ∈ Ww ∧ G.Adj w q
  · rw [ind_pos c1, one_mul]
    exact (h3 p q hpq c1.1 c1.2).trans (le_add_of_nonneg_right t2)
  by_cases c2 : q ∈ Ww ∧ G.Adj w p
  · rw [ind_pos c2, one_mul, load_comm]
    exact (h3 q p hpq.symm c2.1 c2.2).trans (le_add_of_nonneg_left t1)
  have hcond : (p ∉ Ww ∧ p ≠ w ∧ q ∉ Ww ∧ q ≠ w) ∨ (¬ G.Adj w p ∧ ¬ G.Adj w q) := by
    by_cases hp : p ∈ Ww
    · exact Or.inr ⟨fun h => hG w p h (hWw p hp).symm, fun h => c1 ⟨hp, h⟩⟩
    by_cases hq : q ∈ Ww
    · exact Or.inr ⟨fun h => c2 ⟨hq, h⟩, fun h => hG w q h (hWw q hq).symm⟩
    exact Or.inl ⟨hp, hpw, hq, hqw⟩
  rw [h2 p q hpq hcond, abs_zero]
  exact add_nonneg t1 t2
end Montgomery
