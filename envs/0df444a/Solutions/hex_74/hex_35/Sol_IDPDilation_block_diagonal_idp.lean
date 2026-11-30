-- Prove2me | solution 1 for IDPDilation.block_diagonal_idp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:43.484378+00:00
-- url     : https://prove2.me/submissions/2f85d6cb-fb45-403b-94de-69969bb76ee3

import Theorems.hex_78.hex_7e.Thm_IDPDilation_idp_product

open scoped Pointwise
open FourBlockIP.FPT

theorem solution {m₁ m₂ n₁ n₂ : ℕ} (D₁ : Matrix (Fin m₁) (Fin n₁) ℤ)
    (D₂ : Matrix (Fin m₂) (Fin n₂) ℤ) (b₁ : Fin m₁ → ℤ) (b₂ : Fin m₂ → ℤ) (M : ℕ)
    (h₁ : HasIDP ((M : ℝ) • {x : Fin n₁ → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (D₁ i j : ℝ) * x j) = castVec b₁}))
    (h₂ : HasIDP ((M : ℝ) • {x : Fin n₂ → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (D₂ i j : ℝ) * x j) = castVec b₂})) :
    HasIDP ((M : ℝ) • {x : Fin (n₁ + n₂) → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, ((Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks D₁ 0 0 D₂)) i j : ℝ) * x j) = castVec (Fin.append b₁ b₂)}) := by
  classical
  set P₁ := {x : Fin n₁ → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (D₁ i j : ℝ) * x j) = castVec b₁} with hP₁
  set P₂ := {x : Fin n₂ → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (D₂ i j : ℝ) * x j) = castVec b₂} with hP₂
  set A := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks D₁ 0 0 D₂) with hA
  have hrow1 : ∀ (x : Fin (n₁ + n₂) → ℝ) (i : Fin m₁),
      ∑ j, (A (Fin.castAdd m₂ i) j : ℝ) * x j =
        ∑ j, (D₁ i j : ℝ) * x (Fin.castAdd n₂ j) := by
    intro x i
    rw [Fin.sum_univ_add]
    simp [hA, Matrix.reindex_apply]
  have hrow2 : ∀ (x : Fin (n₁ + n₂) → ℝ) (i : Fin m₂),
      ∑ j, (A (Fin.natAdd m₁ i) j : ℝ) * x j =
        ∑ j, (D₂ i j : ℝ) * x (Fin.natAdd n₁ j) := by
    intro x i
    rw [Fin.sum_univ_add]
    simp [hA, Matrix.reindex_apply]
  have hP : {x : Fin (n₁ + n₂) → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec (Fin.append b₁ b₂)} =
      {x | (fun i => x (Fin.castAdd n₂ i)) ∈ P₁ ∧ (fun i => x (Fin.natAdd n₁ i)) ∈ P₂} := by
    ext x
    simp only [Set.mem_ofPred_eq, hP₁, hP₂]
    constructor
    · rintro ⟨hnn, heq⟩
      refine ⟨⟨fun j => hnn _, ?_⟩, ⟨fun j => hnn _, ?_⟩⟩
      · funext i
        have := congrFun heq (Fin.castAdd m₂ i)
        rw [hrow1] at this
        simpa [castVec] using this
      · funext i
        have := congrFun heq (Fin.natAdd m₁ i)
        rw [hrow2] at this
        simpa [castVec] using this
    · rintro ⟨⟨hn1, he1⟩, ⟨hn2, he2⟩⟩
      refine ⟨fun j => Fin.addCases (fun j => hn1 j) (fun j => hn2 j) j, ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · show ∑ j, (A (Fin.castAdd m₂ i) j : ℝ) * x j = castVec (Fin.append b₁ b₂) (Fin.castAdd m₂ i)
        rw [hrow1]
        have := congrFun he1 i
        simpa [castVec] using this
      · show ∑ j, (A (Fin.natAdd m₁ i) j : ℝ) * x j = castVec (Fin.append b₁ b₂) (Fin.natAdd m₁ i)
        rw [hrow2]
        have := congrFun he2 i
        simpa [castVec] using this
  have hsm : ∀ (c : ℝ) (S₁ : Set (Fin n₁ → ℝ)) (S₂ : Set (Fin n₂ → ℝ)),
      c • {x : Fin (n₁ + n₂) → ℝ | (fun i => x (Fin.castAdd n₂ i)) ∈ S₁ ∧
        (fun i => x (Fin.natAdd n₁ i)) ∈ S₂} =
      {x | (fun i => x (Fin.castAdd n₂ i)) ∈ c • S₁ ∧ (fun i => x (Fin.natAdd n₁ i)) ∈ c • S₂} := by
    intro c S₁ S₂
    ext x
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨Set.mem_smul_set.mpr ⟨_, hy1, rfl⟩, Set.mem_smul_set.mpr ⟨_, hy2, rfl⟩⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨y₁, hy₁, e₁⟩ := Set.mem_smul_set.mp hx1
      obtain ⟨y₂, hy₂, e₂⟩ := Set.mem_smul_set.mp hx2
      refine Set.mem_smul_set.mpr ⟨Fin.append y₁ y₂, ⟨?_, ?_⟩, ?_⟩
      · simpa using hy₁
      · simpa using hy₂
      · funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · have := congrFun e₁ i; simpa using this
        · have := congrFun e₂ i; simpa using this
  rw [hP, hsm]
  exact IDPDilation.idp_product _ _ h₁ h₂
