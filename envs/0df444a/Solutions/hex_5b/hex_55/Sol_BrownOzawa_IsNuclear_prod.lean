-- Prove2me | solution 1 for BrownOzawa.IsNuclear.prod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T12:04:51.247169+00:00
-- url     : https://prove2.me/submissions/2b064ae9-9baf-4a27-8912-171bda6e039c

import Definitions.hex_4b.hex_00.Def_BrownOzawa_NuclearConstructions
import Theorems.hex_ce.hex_51.Thm_BrownOzawa_cstarMatrix_nonneg_iff
import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

/-!
# Constructions of nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

* `BrownOzawa.IsNuclear.of_starAlgEquiv`: nuclearity is invariant under ⋆-isomorphism.
* `BrownOzawa.isNuclear_of_comm`: commutative unital C⋆-algebras are nuclear (Proposition 2.4.2),
  from `C(X)` nuclear and Gelfand duality `A ≅ C(Â)`.
* `BrownOzawa.IsNuclear.prod`: the direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear.

For the direct sum, approximations `A → Mₖ(ℂ) → A` and `B → Mₗ(ℂ) → B` are put side by side:
`(a, b) ↦ diag(φ₁(a), φ₂(b)) ∈ M_{k+l}(ℂ)` and `T ↦ (ψ₁(T₁₁), ψ₂(T₂₂))`, where `T₁₁, T₂₂` are the
diagonal corners. Complete positivity into `A ⊕ B` is checked through the injective
⋆-homomorphism `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`, and the corners are contractions since
`diag(T₁₁, 0) = P T P` with `P = diag(1, 0)`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]



end



/-! ### Direct sums -/

namespace ProdSum

section

variable {A B X : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra X] [PartialOrder X] [StarOrderedRing X]







end

section

variable {k l : ℕ}



section

variable (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ)






end



lemma blk_apply (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    blk k l p = blkF p := rfl

lemma blk_injective : Function.Injective (blk k l) := by
  intro p q h
  refine Prod.ext (CStarMatrix.ext fun i j => ?_) (CStarMatrix.ext fun i j => ?_)
  · simpa [blk_apply] using congrArg (fun T => T (.inl i) (.inl j)) h
  · simpa [blk_apply] using congrArg (fun T => T (.inr i) (.inr j)) h



lemma cor₁_cp (k l n : ℕ) (M : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ))
    (hM : 0 ≤ M) : 0 ≤ M.map (cor₁ k l) := by
  refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
  have h := (cstarMatrix_nonneg_iff M).mp hM fun p => Sum.elim (v p) 0
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, star_zero,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h



lemma cor₂_cp (k l n : ℕ) (M : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ))
    (hM : 0 ≤ M) : 0 ≤ M.map (cor₂ k l) := by
  refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
  have h := (cstarMatrix_nonneg_iff M).mp hM fun p => Sum.elim 0 (v p)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, star_zero,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at h
  exact h

@[simp] lemma cor₁_apply (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) (i j : Fin k) :
    cor₁ k l T i j = T (.inl i) (.inl j) := rfl

@[simp] lemma cor₂_apply (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) (i j : Fin l) :
    cor₂ k l T i j = T (.inr i) (.inr j) := rfl

lemma cor₁_blk (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    cor₁ k l (blk k l p) = p.1 := CStarMatrix.ext fun _ _ => rfl

lemma cor₂_blk (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    cor₂ k l (blk k l p) = p.2 := CStarMatrix.ext fun _ _ => rfl

lemma norm_one_matrix_le (m : ℕ) : ‖(1 : CStarMatrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (CStarMatrix (Fin m) (Fin m) ℂ) with h | h
  · simp [Subsingleton.elim (1 : CStarMatrix (Fin m) (Fin m) ℂ) 0]
  · rw [CStarRing.norm_one]

/-- A compression `P T P` by an element of norm at most one is a contraction. -/
lemma norm_compress_le {P T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ} (hP : ‖P‖ ≤ 1) :
    ‖P * T * P‖ ≤ ‖T‖ :=
  calc ‖P * T * P‖ ≤ ‖P‖ * ‖T‖ * ‖P‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖T‖ * 1 := by gcongr
    _ = ‖T‖ := by ring

lemma norm_cor₁_le (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) : ‖cor₁ k l T‖ ≤ ‖T‖ := by
  set P := blk k l (1, 0)
  have hP : ‖P‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le _ _).trans (by
    rw [Prod.norm_def, norm_zero]
    exact max_le (norm_one_matrix_le k) zero_le_one)
  have h1 : blk k l (cor₁ k l T, 0) = P * T * P := by
    refine CStarMatrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P, blk_apply, blkF_ll, blkF_lr, blkF_rl, blkF_rr, cor₁_apply, CStarMatrix.mul_apply,
        Fintype.sum_sum_type, CStarMatrix.one_apply]
  have h2 : ‖cor₁ k l T‖ = ‖blk k l (cor₁ k l T, 0)‖ := by
    rw [NonUnitalStarAlgHom.norm_map _ blk_injective, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)]
  rw [h2, h1]
  exact norm_compress_le hP

lemma norm_cor₂_le (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) : ‖cor₂ k l T‖ ≤ ‖T‖ := by
  set P := blk k l (0, 1)
  have hP : ‖P‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le _ _).trans (by
    rw [Prod.norm_def, norm_zero]
    exact max_le zero_le_one (norm_one_matrix_le l))
  have h1 : blk k l (0, cor₂ k l T) = P * T * P := by
    refine CStarMatrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P, blk_apply, blkF_ll, blkF_lr, blkF_rl, blkF_rr, cor₂_apply, CStarMatrix.mul_apply,
        Fintype.sum_sum_type, CStarMatrix.one_apply]
  have h2 : ‖cor₂ k l T‖ = ‖blk k l (0, cor₂ k l T)‖ := by
    rw [NonUnitalStarAlgHom.norm_map _ blk_injective, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _)]
  rw [h2, h1]
  exact norm_compress_le hP

end

end ProdSum

end BrownOzawa
end

/-!
# Constructions of nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

* `BrownOzawa.IsNuclear.of_starAlgEquiv`: nuclearity is invariant under ⋆-isomorphism.
* `BrownOzawa.isNuclear_of_comm`: commutative unital C⋆-algebras are nuclear (Proposition 2.4.2),
  from `C(X)` nuclear and Gelfand duality `A ≅ C(Â)`.
* `BrownOzawa.IsNuclear.prod`: the direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear.

For the direct sum, approximations `A → Mₖ(ℂ) → A` and `B → Mₗ(ℂ) → B` are put side by side:
`(a, b) ↦ diag(φ₁(a), φ₂(b)) ∈ M_{k+l}(ℂ)` and `T ↦ (ψ₁(T₁₁), ψ₂(T₂₂))`, where `T₁₁, T₂₂` are the
diagonal corners. Complete positivity into `A ⊕ B` is checked through the injective
⋆-homomorphism `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`, and the corners are contractions since
`diag(T₁₁, 0) = P T P` with `P = diag(1, 0)`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

end

/-! ### Direct sums -/

section
open BrownOzawa.ProdSum

section

variable {A B X : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra X] [PartialOrder X] [StarOrderedRing X]

end

section

variable {k l : ℕ}

section

variable (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ)

end

end

end
open ProdSum
theorem solution {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsNuclear A) (hB : IsNuclear B) : IsNuclear (A × B) := by
  classical
  intro F ε hε
  obtain ⟨k, φ₁, ψ₁, hφ₁, hψ₁, h₁⟩ := hA (F.image Prod.fst) ε hε
  obtain ⟨l, φ₂, ψ₂, hφ₂, hψ₂, h₂⟩ := hB (F.image Prod.snd) ε hε
  set R := CStarMatrix.reindexₐ ℂ ℂ (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k + l))
  let φ : A × B →CP CStarMatrix (Fin (k + l)) (Fin (k + l)) ℂ :=
    cpComp (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap R) <| cpComp (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (blk k l)) <|
      prodCP (cpComp φ₁ (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (NonUnitalStarAlgHom.fst ℂ A B)))
        (cpComp φ₂ (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (NonUnitalStarAlgHom.snd ℂ A B)))
  let ψ : CStarMatrix (Fin (k + l)) (Fin (k + l)) ℂ →CP A × B :=
    cpComp (prodCP (cpComp ψ₁ ⟨cor₁ k l, cor₁_cp k l⟩) (cpComp ψ₂ ⟨cor₂ k l, cor₂_cp k l⟩))
      (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap R.symm)
  have hφ : ∀ x, φ x = R (blk k l (φ₁ x.1, φ₂ x.2)) := fun _ => rfl
  have hψ : ∀ T, ψ T = (ψ₁ (cor₁ k l (R.symm T)), ψ₂ (cor₂ k l (R.symm T))) := fun _ => rfl
  refine ⟨k + l, φ, ψ, fun x => ?_, fun T => ?_, fun x hx => ?_⟩
  · rw [hφ]
    refine (NonUnitalStarAlgHom.norm_apply_le R _).trans <|
      (NonUnitalStarAlgHom.norm_apply_le (blk k l) _).trans ?_
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (hφ₁ _) (hφ₂ _)
  · rw [hψ, Prod.norm_def]
    have hR : ‖R.symm T‖ ≤ ‖T‖ := NonUnitalStarAlgHom.norm_apply_le R.symm T
    exact max_le ((hψ₁ _).trans ((norm_cor₁_le _).trans hR))
      ((hψ₂ _).trans ((norm_cor₂_le _).trans hR))
  · rw [hφ, hψ, R.symm_apply_apply, cor₁_blk, cor₂_blk, id, Prod.norm_def]
    exact max_lt (h₁ _ (Finset.mem_image_of_mem _ hx)) (h₂ _ (Finset.mem_image_of_mem _ hx))
