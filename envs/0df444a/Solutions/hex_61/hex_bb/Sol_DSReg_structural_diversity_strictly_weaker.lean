-- Prove2me | solution 1 for DSReg.structural_diversity_strictly_weaker
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:14:44.018165+00:00
-- url     : https://prove2.me/submissions/80236246-4b89-4a50-ba31-012c54167c3d

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (S : Fin d → Set (Fin p)) :
    (SSIntersection S → StructuralDiversity S) ∧
    (SSOverlapRank S → StructuralDiversity S) ∧
    (NonInclusion S → StructuralDiversity S) ∧
    (StructuralVariability S → StructuralDiversity S) ∧
    (SSIntersection S → NonInclusion S) ∧
    (SSOverlapRank S → NonInclusion S) ∧
    (∃ (d' p' : ℕ) (S' : Fin d' → Set (Fin p')), StructuralDiversity S' ∧ ¬ SSIntersection S') ∧
    (∃ (d' p' : ℕ) (S' : Fin d' → Set (Fin p')), StructuralDiversity S' ∧ ¬ SSOverlapRank S') ∧
    (∃ (d' p' : ℕ) (S' : Fin d' → Set (Fin p')), StructuralDiversity S' ∧ ¬ NonInclusion S') ∧
    (∃ (d' p' : ℕ) (S' : Fin d' → Set (Fin p')),
      StructuralDiversity S' ∧ ¬ StructuralVariability S') := by
  classical
  have ni : ∀ {d p : ℕ} {T : Fin d → Set (Fin p)}, NonInclusion T → StructuralDiversity T :=
    fun h i j hij e => h i j hij e.le
  have inter : ∀ {d p : ℕ} {T : Fin d → Set (Fin p)}, SSIntersection T → NonInclusion T := by
    intro d p T h i j hij sub
    obtain ⟨C, _, he⟩ := h i
    have hi : i ∈ ⋂ r ∈ C, {i | r ∈ T i} := he.symm ▸ Set.mem_singleton i
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at hi
    have hj : j ∈ ⋂ r ∈ C, {i | r ∈ T i} := by
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      exact fun r hr => sub (hi r hr)
    rw [he] at hj
    exact hij hj.symm
  have rank : ∀ {d p : ℕ} {T : Fin d → Set (Fin p)}, SSOverlapRank T → NonInclusion T := by
    intro d p T h i j hij sub
    have he : (⋃ k ∈ ({i,j} : Finset (Fin d)), T k) = T j := by ext x; simp; aesop
    have hn := h {i,j} (by simp [hij]) j (by simp)
    rw [he] at hn
    omega
  let T : Fin 2 → Set (Fin 1) := fun i => if i = 0 then ∅ else Set.univ
  have sd : StructuralDiversity T := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [T] <;> exact Set.empty_ne_univ
  have hn : ¬ NonInclusion T := fun h => h 0 1 (by decide) (by simp [T])
  refine ⟨fun h => ni (inter h), fun h => ni (rank h), ni, ?_, inter, rank,
    ⟨2,1,T,sd,fun h => hn (inter h)⟩, ⟨2,1,T,sd,fun h => hn (rank h)⟩,
    ⟨2,1,T,sd,hn⟩, ⟨2,1,T,sd,?_⟩⟩
  · intro h i j hij e
    have := h i j hij
    simp [e] at this
  · intro h
    have := h 0 1 (by decide)
    have top : (symmDiff (∅ : Set (Fin 1)) Set.univ).ncard ≤ 1 := by simpa using Set.ncard_le_ncard (Set.subset_univ (symmDiff (∅ : Set (Fin 1)) Set.univ))
    simp [T] at this
    omega

end DSReg
