-- Prove2me | solution 1 for UnionShapley.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T07:50:14.57273+00:00
-- url     : https://prove2.me/submissions/7e7b452c-224d-40d4-a725-15f214a31d5d

import Mathlib
import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

open UnionShapley

namespace USP2

/-- Sum over the coalitions of `insert i P` containing `i`. -/
lemma sum_mem (P : Finset ℕ) (i : ℕ) (hi : i ∉ P) (f : Finset ℕ → ℝ) :
    ∑ T ∈ (insert i P).powerset.filter (fun T => i ∈ T), f T
      = ∑ S ∈ P.powerset, f (insert i S) := by
  rw [Finset.sum_filter, Finset.sum_powerset_insert hi]
  have : ∑ t ∈ P.powerset, (if i ∈ t then f t else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg (fun h => hi (Finset.mem_powerset.1 ht h))]
  rw [this, zero_add]
  exact Finset.sum_congr rfl fun t _ => if_pos (Finset.mem_insert_self i t)

/-- The weights `β` compute `ψ` on the player set `N`. -/
def Weights (ψ : PlayerValue) (N : Finset ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ (v : Game) (i : ℕ), i ∈ N →
    ψ N v i = ∑ T ∈ N.powerset.filter (fun T => i ∈ T), β T.card * (v T - v (T.erase i))

lemma weights_insert {ψ : PlayerValue} {P : Finset ℕ} {i : ℕ} {β : ℕ → ℝ} (hi : i ∉ P)
    (h : Weights ψ (insert i P) β) (v : Game) :
    ψ (insert i P) v i = ∑ S ∈ P.powerset, β (S.card + 1) * (v (insert i S) - v S) := by
  rw [h v i (Finset.mem_insert_self i P), sum_mem P i hi]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
  rw [Finset.card_insert_of_notMem hiS, Finset.erase_insert hiS]

/-- Expansion on two extra players. -/
lemma weights_insert2 {ψ : PlayerValue} {M : Finset ℕ} {i j : ℕ} {β : ℕ → ℝ} (hij : i ≠ j)
    (hi : i ∉ M) (hj : j ∉ M) (h : Weights ψ (insert i (insert j M)) β) (v : Game) :
    ψ (insert i (insert j M)) v i =
      ∑ S ∈ M.powerset, (β (S.card + 1) * (v (insert i S) - v S)
        + β (S.card + 2) * (v (insert i (insert j S)) - v (insert j S))) := by
  have hi' : i ∉ insert j M := by simp [hij, hi]
  rw [weights_insert hi' h, Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hjS : j ∉ S := fun h => hj (Finset.mem_powerset.1 hS h)
  rw [Finset.card_insert_of_notMem hjS]

/-- Null Player Out ties the weights of consecutive sizes together. -/
lemma weight_rel {ψ : PlayerValue} (hN : PlayerNullOut ψ) {M : Finset ℕ} {i j : ℕ}
    {β γ : ℕ → ℝ} (hij : i ≠ j) (hi : i ∉ M) (hj : j ∉ M)
    (hβ : Weights ψ (insert i (insert j M)) β) (hγ : Weights ψ (insert i M) γ)
    {A : Finset ℕ} (hA : A ⊆ M) :
    γ (A.card + 1) = β (A.card + 1) + β (A.card + 2) := by
  classical
  let v : Game := ⟨fun T => if T.erase j = insert i A then 1 else 0, by
    rw [if_neg]
    intro h
    have : i ∈ (∅ : Finset ℕ).erase j := by rw [h]; exact Finset.mem_insert_self i A
    simp at this⟩
  have hv : ∀ T, v T = if T.erase j = insert i A then 1 else 0 := fun _ => rfl
  have her : (insert i (insert j M)).erase j = insert i M := by
    rw [Finset.erase_insert_of_ne hij, Finset.erase_insert hj]
  have hnull : IsNullPlayer (insert i (insert j M)) v j := by
    refine ⟨by simp, fun T hT => ?_⟩
    have hjT : j ∉ T := fun h => by simpa using hT h
    rw [hv, hv, Finset.erase_insert hjT, Finset.erase_eq_of_notMem hjT]
  have key := hN _ v i j hnull (by rw [her]; exact Finset.mem_insert_self i M)
  rw [her, ← ψ.is_local, weights_insert2 hij hi hj hβ, weights_insert hi hγ] at key
  have inj : ∀ S ∈ M.powerset, (insert i S = insert i A ↔ S = A) := by
    intro S hS
    constructor
    · intro h
      have h1 : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
      have h2 : i ∉ A := fun h => hi (hA h)
      rw [← Finset.erase_insert h1, h, Finset.erase_insert h2]
    · rintro rfl; rfl
  have e1 : ∀ S ∈ M.powerset, v (insert i S) = (if S = A then 1 else 0) := by
    intro S hS
    have hjS : j ∉ insert i S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hij.symm, fun h => hj (Finset.mem_powerset.1 hS h)⟩
    rw [hv, Finset.erase_eq_of_notMem hjS]
    simp only [inj S hS]
  have e2 : ∀ S ∈ M.powerset, v (insert i (insert j S)) = (if S = A then 1 else 0) := by
    intro S hS
    have hjS : j ∉ S := fun h => hj (Finset.mem_powerset.1 hS h)
    rw [hv, Finset.erase_insert_of_ne hij, Finset.erase_insert hjS]
    simp only [inj S hS]
  have e0 : ∀ T, i ∉ T → v T = 0 := by
    intro T hT
    rw [hv, if_neg]
    intro h
    exact hT (Finset.mem_of_mem_erase (h ▸ Finset.mem_insert_self i A))
  have lhs : ∀ S ∈ M.powerset, (β (S.card + 1) * (v (insert i S) - v S)
        + β (S.card + 2) * (v (insert i (insert j S)) - v (insert j S)))
        = if S = A then β (S.card + 1) + β (S.card + 2) else 0 := by
    intro S hS
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    rw [e1 S hS, e2 S hS, e0 S hiS, e0 (insert j S) (by simp [hij, hiS])]
    split_ifs <;> ring
  have rhs : ∀ S ∈ M.powerset, γ (S.card + 1) * (v (insert i S) - v S)
        = if S = A then γ (S.card + 1) else 0 := by
    intro S hS
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    rw [e1 S hS, e0 S hiS]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl lhs, Finset.sum_congr rfl rhs, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_powerset.2 hA), if_pos (Finset.mem_powerset.2 hA)] at key
  exact key.symm

/-- The loss of `i` when `j` leaves is a second-difference sum, symmetric in `i, j`. -/
lemma diff_eq {ψ : PlayerValue} (h : IsConsistentSemivalue ψ) {M : Finset ℕ} {i j : ℕ}
    {β : ℕ → ℝ} (hij : i ≠ j) (hi : i ∉ M) (hj : j ∉ M)
    (hβ : Weights ψ (insert i (insert j M)) β) (v : Game) :
    ψ (insert i (insert j M)) v i - ψ (insert i M) v i =
      ∑ S ∈ M.powerset, β (S.card + 2) *
        (v (insert i (insert j S)) - v (insert j S) - v (insert i S) + v S) := by
  obtain ⟨γ, -, -, hγ⟩ := h.1 (insert i M) (Finset.insert_nonempty i M)
  rw [weights_insert2 hij hi hj hβ, weights_insert hi hγ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [weight_rel h.2 hij hi hj hβ hγ (Finset.mem_powerset.1 hS)]
  ring

end USP2

open USP2 in
theorem solution (ψ : PlayerValue) (hψ : IsConsistentSemivalue ψ) :
    PlayerBalancedContributions ψ := by
  intro N v i j hiN hjN hij
  obtain ⟨β, -, -, hβ⟩ := hψ.1 N ⟨i, hiN⟩
  set M := (N.erase i).erase j with hM
  have hi : i ∉ M := by simp [hM]
  have hj : j ∉ M := by simp [hM]
  have hN1 : N = insert i (insert j M) := by
    rw [hM, Finset.insert_erase (Finset.mem_erase.2 ⟨hij.symm, hjN⟩), Finset.insert_erase hiN]
  have hN2 : N = insert j (insert i M) := by rw [hN1, Finset.insert_comm]
  have h1 : N.erase j = insert i M := by
    rw [hN1, Finset.erase_insert_of_ne hij, Finset.erase_insert hj]
  have h2 : N.erase i = insert j M := by
    rw [hN2, Finset.erase_insert_of_ne hij.symm, Finset.erase_insert hi]
  have d1 := diff_eq hψ hij hi hj (β := β) (hN1 ▸ hβ) v
  have d2 := diff_eq hψ hij.symm hj hi (β := β) (hN2 ▸ hβ) v
  rw [← ψ.is_local, ← ψ.is_local, h1, h2]
  rw [← hN1] at d1
  rw [← hN2] at d2
  rw [d1, d2]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.insert_comm i j S]
  ring
