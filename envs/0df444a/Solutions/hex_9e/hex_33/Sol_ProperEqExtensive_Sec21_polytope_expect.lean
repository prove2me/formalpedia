-- Prove2me | solution 1 for ProperEqExtensive.Sec21.polytope_expect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:14:25.029952+00:00
-- url     : https://prove2.me/submissions/3a063f71-cc73-495b-867a-b79f5daaf541

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec21

open ProperEqExtensive Classical

/-- Resampling one coordinate of a product weight. -/
theorem pex_resample {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (π : ∀ j, S j → ℝ) (k : ι) (hk : ∑ a, π k a = 1) (f : (∀ j, S j) → ℝ) :
    ∑ s, (∏ j, π j (s j)) * f s =
      ∑ s, (∏ j, π j (s j)) * ∑ a, π k a * f (Function.update s k a) := by
  set e := Equiv.piSplitAt k S with he
  have hprod : ∀ p : S k × (∀ j : {j // j ≠ k}, S j),
      ∏ j, π j (e.symm p j) = π k p.1 * ∏ j : {j // j ≠ k}, π j (p.2 j) := by
    intro p
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
    congr 1
    · simp [he, Equiv.piSplitAt]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [he, Equiv.piSplitAt, j.2]
  have hupd : ∀ (p : S k × (∀ j : {j // j ≠ k}, S j)) (a : S k),
      Function.update (e.symm p) k a = e.symm (a, p.2) := by
    intro p a
    funext j
    by_cases hj : j = k
    · subst hj; simp [he, Equiv.piSplitAt]
    · rw [Function.update_of_ne hj]; simp [he, Equiv.piSplitAt, hj]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  simp_rw [hprod, hupd, Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hk, one_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  ring

variable {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]

theorem pex_affine (G : VGame ι κ) (hG : G.IsPolytopeGame) (i j : ι) (x : ∀ k, κ k → ℝ)
    (hx : ∀ k, x k ∈ convexHull ℝ (G.V k : Set (κ k → ℝ))) (p : ↥(G.V j) → ℝ)
    (hp : IsMixed p) :
    G.u i (Function.update x j (∑ a, p a • (a : κ j → ℝ))) =
      ∑ a, p a * G.u i (Function.update x j (a : κ j → ℝ)) := by
  set C := convexHull ℝ (G.V j : Set (κ j → ℝ))
  let f : (κ j → ℝ) → ℝ := fun y => G.u i (Function.update x j y)
  have haff : ∀ y ∈ C, ∀ z ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • y + b • z) = a * f y + b * f z := by
    intro y hy z hz a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact hG.2.2 i j x hx y hy z hz a ha (by linarith)
  have hcv : ConvexOn ℝ C f := ⟨convex_convexHull ℝ _, fun y hy z hz a b ha hb hab =>
    le_of_eq (by rw [haff y hy z hz a b ha hb hab]; simp [smul_eq_mul])⟩
  have hcc : ConcaveOn ℝ C f := ⟨convex_convexHull ℝ _, fun y hy z hz a b ha hb hab =>
    le_of_eq (by rw [haff y hy z hz a b ha hb hab]; simp [smul_eq_mul])⟩
  have hmem : ∀ a ∈ (Finset.univ : Finset ↥(G.V j)), (a : κ j → ℝ) ∈ C :=
    fun a _ => subset_convexHull ℝ _ a.2
  have h1 := hcv.map_sum_le (fun a _ => hp.1 a) hp.2 hmem
  have h2 := hcc.le_map_sum (fun a _ => hp.1 a) hp.2 hmem
  simp only [smul_eq_mul] at h1 h2
  exact le_antisymm h1 h2

theorem pex_expect_mem (G : VGame ι κ) (π : ∀ i, ↥(G.V i) → ℝ) (hπ : NFGame.IsMixedProfile π)
    (j : ι) : G.expect π j ∈ convexHull ℝ (G.V j : Set (κ j → ℝ)) :=
  (convex_convexHull ℝ _).sum_mem (fun a _ => (hπ j).1 a) (hπ j).2
    (fun a _ => subset_convexHull ℝ _ a.2)

theorem pex_expUtil (G : VGame ι κ) (hG : G.IsPolytopeGame) (π : ∀ i, ↥(G.V i) → ℝ)
    (hπ : NFGame.IsMixedProfile π) (i : ι) : G.toNF.expUtil i π = G.u i (G.expect π) := by
  let y : Finset ι → (∀ j, ↥(G.V j)) → ∀ j, κ j → ℝ := fun A s j =>
    if j ∈ A then G.expect π j else ((s j : ↥(G.V j)) : κ j → ℝ)
  have hyh : ∀ A s j, y A s j ∈ convexHull ℝ (G.V j : Set (κ j → ℝ)) := by
    intro A s j
    simp only [y]
    split_ifs
    · exact pex_expect_mem G π hπ j
    · exact subset_convexHull ℝ _ (s j).2
  have claim : ∀ A : Finset ι, G.toNF.expUtil i π = ∑ s, (∏ j, π j (s j)) * G.u i (y A s) := by
    intro A
    induction A using Finset.induction_on with
    | empty => unfold NFGame.expUtil; simp [y]; rfl
    | insert k A hk ih =>
      rw [ih, pex_resample π k (hπ k).2]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have e1 : ∀ a : ↥(G.V k), y A (Function.update s k a) =
          Function.update (y A s) k (a : κ k → ℝ) := by
        intro a
        funext j
        by_cases hj : j = k
        · subst hj; simp [y, hk]
        · rw [Function.update_of_ne hj]; simp [y, hj]
      have e2 : y (insert k A) s = Function.update (y A s) k (G.expect π k) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [y]
        · rw [Function.update_of_ne hj]; simp [y, hj]
      simp_rw [e1]
      rw [e2, ← pex_affine G hG i k (y A s) (hyh A s) (π k) (hπ k)]
      rfl
  rw [claim Finset.univ]
  have hy : ∀ s, y Finset.univ s = G.expect π := fun s => by funext j; simp [y]
  simp_rw [hy, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun j a => π j a)]
  rw [Finset.prod_eq_one (fun j _ => (hπ j).2), one_mul]

theorem polytope_expect' (G : VGame ι κ) (hG : G.IsPolytopeGame) (π : ∀ i, ↥(G.V i) → ℝ)
    (hπ : NFGame.IsMixedProfile π) :
    (∀ i, G.toNF.expUtil i π = G.u i (G.expect π)) ∧
      (G.toNF.IsNash π ↔ ∀ (i : ι) (a : ↥(G.V i)),
        G.u i (Function.update (G.expect π) i (a : κ i → ℝ)) ≤ G.u i (G.expect π)) := by
  have hE := pex_expUtil G hG π hπ
  have hdev : ∀ i (a : ↥(G.V i)), G.toNF.devUtil i a π =
      G.u i (Function.update (G.expect π) i (a : κ i → ℝ)) := by
    intro i a
    unfold NFGame.devUtil
    have hmix : NFGame.IsMixedProfile (Function.update π i (pureMixed a)) := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        refine ⟨fun b => by unfold pureMixed; split_ifs <;> norm_num, ?_⟩
        simp only [pureMixed]
        rw [Finset.sum_eq_single a]
        · exact if_pos rfl
        · intro b _ hb; exact if_neg hb
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [Function.update_of_ne hj]; exact hπ j
    rw [pex_expUtil G hG _ hmix]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold VGame.expect
      simp only [Function.update_self, pureMixed]
      refine (Fintype.sum_eq_single a (fun b hb => ?_)).trans ?_
      · rw [if_neg hb, zero_smul]
      · rw [if_pos rfl, one_smul]
    · rw [Function.update_of_ne hj]
      unfold VGame.expect
      simp [hj]
  refine ⟨hE, ⟨fun h i a => ?_, fun h => ⟨hπ, fun i a => ?_⟩⟩⟩
  · have := h.2 i a
    rwa [hdev, hE] at this
  · rw [hdev, hE]; exact h i a

end ProperEqExtensive.Sec21

open ProperEqExtensive Classical in
theorem solution {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (hG : G.IsPolytopeGame) (π : ∀ i, ↥(G.V i) → ℝ)
    (hπ : NFGame.IsMixedProfile π) :
    (∀ i, G.toNF.expUtil i π = G.u i (G.expect π)) ∧
      (G.toNF.IsNash π ↔ ∀ (i : ι) (a : ↥(G.V i)),
        G.u i (Function.update (G.expect π) i (a : κ i → ℝ)) ≤ G.u i (G.expect π)) :=
  ProperEqExtensive.Sec21.polytope_expect' G hG π hπ
