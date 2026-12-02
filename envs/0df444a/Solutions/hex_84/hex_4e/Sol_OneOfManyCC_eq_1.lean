-- Prove2me | solution 1 for OneOfManyCC.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:50:59.873152+00:00
-- url     : https://prove2.me/submissions/5daf3c6f-bbe3-4d3c-978c-161dbff464a1

import Mathlib
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_44.hex_b4.Def_OneOfManyCC_LeafSets

section
namespace OneOfManyCC
namespace Dev.Eq1

theorem eval_of_mem {A B O : Type} (P : Protocol A B O) :
    ∀ (w : List Bool) (v : O) (X : A) (Y : B), P.leafOutput w = some v →
      X ∈ P.aliceSet w → Y ∈ P.bobSet w → P.eval X Y = v := by
  induction P with
  | leaf o =>
    intro w v X Y hw _ _
    cases w with
    | nil => simp [Protocol.leafOutput] at hw; simp [Protocol.eval, hw]
    | cons b w => simp [Protocol.leafOutput] at hw
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro w v X Y hw hX hY
    cases w with
    | nil => simp [Protocol.leafOutput] at hw
    | cons b w =>
      cases b with
      | false =>
        simp only [Protocol.leafOutput] at hw
        simp only [Protocol.aliceSet, Set.mem_setOf_eq] at hX
        simp only [Protocol.bobSet] at hY
        simp [Protocol.eval, hX.1, ih₀ w v X Y hw hX.2 hY]
      | true =>
        simp only [Protocol.leafOutput] at hw
        simp only [Protocol.aliceSet, Set.mem_setOf_eq] at hX
        simp only [Protocol.bobSet] at hY
        simp [Protocol.eval, hX.1, ih₁ w v X Y hw hX.2 hY]
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro w v X Y hw hX hY
    cases w with
    | nil => simp [Protocol.leafOutput] at hw
    | cons b w =>
      cases b with
      | false =>
        simp only [Protocol.leafOutput] at hw
        simp only [Protocol.bobSet, Set.mem_setOf_eq] at hY
        simp only [Protocol.aliceSet] at hX
        simp [Protocol.eval, hY.1, ih₀ w v X Y hw hX hY.2]
      | true =>
        simp only [Protocol.leafOutput] at hw
        simp only [Protocol.bobSet, Set.mem_setOf_eq] at hY
        simp only [Protocol.aliceSet] at hX
        simp [Protocol.eval, hY.1, ih₁ w v X Y hw hX hY.2]

end Dev.Eq1

theorem chk_eq_1 {A B O : Type} [Fintype A] [Fintype B] [Fintype O] (R : A → B → O → Prop)
    (hR : IsTotal R) (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ min (Fintype.card A) (Fintype.card B))
    (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (hP : P.SolvesOn (OneOut k R) Set.univ Set.univ)
    (w : List Bool) (i : Fin k) (o : O) (hw : P.leafOutput w = some (i, o))
    (x : A) (hx : x ∈ P.projS w) (y : B) (hy : y ∈ P.projT w) :
    R x y o := by
  obtain ⟨i₁, ⟨o₁, h₁⟩, X, hX, rfl⟩ := hx
  obtain ⟨i₂, ⟨o₂, h₂⟩, Y, hY, rfl⟩ := hy
  rw [hw] at h₁ h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
  obtain ⟨rfl, -⟩ := h₁
  obtain ⟨rfl, -⟩ := h₂
  have := hP X (Set.mem_univ _) Y (Set.mem_univ _)
  rw [Dev.Eq1.eval_of_mem P w _ X Y hw hX hY] at this
  exact this

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_eq_1 := @OneOfManyCC.chk_eq_1
