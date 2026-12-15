-- Prove2me | solution 1 for BrownOzawa.isNuclear_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T08:06:06.399141+00:00
-- url     : https://prove2.me/submissions/ecbd0ad5-4e10-40b5-9418-f3f19859a200

import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Theorems.hex_38.hex_36.Thm_BrownOzawa_exists_cp_iff_choi_nonneg
import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]





















end

/-! ### Commutative C⋆-algebras are nuclear -/

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]



omit [CompactSpace X] [T2Space X] in
lemma diagHom_apply_self {k : ℕ} (x : Fin k → X) (f : C(X, ℂ)) (j : Fin k) :
    diagHom x f j j = f (x j) := by
  change Matrix.diagonal (fun j => f (x j)) j j = f (x j)
  simp







omit [CompactSpace X] [T2Space X] in
lemma star_sqrtCM_mul_self (g : C(X, ℝ)) (hg : ∀ y, 0 ≤ g y) :
    star (sqrtCM g) * sqrtCM g = ofRealCM g := by
  ext y
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, sqrtCM, ofRealCM,
    ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg y)]



omit [T2Space X] in
lemma sumDiag_apply {k : ℕ} (ρ : Fin k → C(X, ℝ)) (T : CStarMatrix (Fin k) (Fin k) ℂ) (y : X) :
    sumDiag ρ T y = ∑ j, T j j * (ρ j y : ℂ) := by
  simp [sumDiag, ofRealCM]

omit [T2Space X] in
lemma choi_sumDiag {k : ℕ} (ρ : Fin k → C(X, ℝ)) (hρ : ∀ j y, 0 ≤ ρ j y) :
    choi (sumDiag ρ) = ∑ l, rankOne (Pi.single l (sqrtCM (ρ l))) := by
  refine CStarMatrix.ext fun p q => ?_
  rw [CStarMatrix.sum_apply']
  simp only [choi, rankOne_apply]
  change ∑ j, (matrixUnit p q) j j • ofRealCM (ρ j) = _
  simp only [matrixUnit, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb])
      (by simp), Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb])
      (by simp)]
    simp [star_sqrtCM_mul_self _ (hρ p)]
  · rw [Finset.sum_eq_zero (fun b _ => by
        by_cases hb : p = b
        · subst hb; simp [Ne.symm hpq]
        · simp [hb]),
      Finset.sum_eq_zero (fun b _ => by
        by_cases hb : p = b
        · subst hb; simp [Ne.symm hpq]
        · simp [Pi.single_apply, Ne.symm hb])]

omit [T2Space X] in
/-- `sumDiag` is completely positive. -/
lemma exists_cp_sumDiag {k : ℕ} (ρ : Fin k → C(X, ℝ)) (hρ : ∀ j y, 0 ≤ ρ j y) :
    ∃ ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP C(X, ℂ), ψ.toLinearMap = sumDiag ρ := by
  refine (exists_cp_iff_choi_nonneg _).mpr ?_
  rw [choi_sumDiag ρ hρ]
  exact Finset.sum_nonneg fun l _ => rankOne_nonneg _

omit [T2Space X] in
lemma norm_sumDiag_le {k : ℕ} (ρ : Fin k → C(X, ℝ)) (hρ : ∀ j y, 0 ≤ ρ j y)
    (hsum : ∀ y, ∑ j, ρ j y = 1) (T : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖sumDiag ρ T‖ ≤ ‖T‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => ?_
  rw [sumDiag_apply]
  calc ‖∑ j, T j j * (ρ j y : ℂ)‖ ≤ ∑ j, ‖T j j * (ρ j y : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖T‖ * ρ j y := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ j y)]
        exact mul_le_mul_of_nonneg_right CStarMatrix.norm_entry_le_norm (hρ j y)
    _ = ‖T‖ := by rw [← Finset.mul_sum, hsum, mul_one]

end
end BrownOzawa
end

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

end

/-! ### Commutative C⋆-algebras are nuclear -/

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
theorem solution : IsNuclear C(X, ℂ) := by
  classical
  intro F ε hε
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  -- the open sets on which every `f ∈ F` varies by less than `δ`
  let V : X → Set X := fun y => ⋂ f ∈ F, {x | ‖f x - f y‖ < δ}
  have hVo : ∀ y, IsOpen (V y) := fun y =>
    isOpen_biInter_finset fun f _ => isOpen_lt (by fun_prop) continuous_const
  have hVy : ∀ y, y ∈ V y := fun y => Set.mem_iInter₂.mpr fun f _ => by simpa using hδ0
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hVy y⟩)
  let k := t.card
  let pts : Fin k → X := fun j => (t.equivFin.symm j : X)
  have hcover : (Set.univ : Set X) ⊆ ⋃ j, V (pts j) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, ?_⟩
    simpa [pts] using hxy
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun j => V (pts j)) (fun j => hVo _) hcover
  have hρ0 : ∀ j y, 0 ≤ ρ j y := fun j y => ρ.nonneg j y
  have hρ1 : ∀ y, ∑ j, ρ j y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ y)
  obtain ⟨ψ, hψ⟩ := exists_cp_sumDiag (fun j => ρ j) hρ0
  have hψapp : ∀ T, ψ T = sumDiag (fun j => ρ j) T := fun T => by rw [← hψ]; rfl
  refine ⟨k, diagCP pts, ψ, fun f => NonUnitalStarAlgHom.norm_apply_le (diagHom pts) f,
    fun T => by rw [hψapp]; exact norm_sumDiag_le _ hρ0 hρ1 T, fun f hf => ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ hδ0.le).mpr fun x => ?_) (half_lt_self hε)
  rw [hψapp, ContinuousMap.sub_apply, sumDiag_apply]
  have hdiag : ∀ j, (diagCP pts f) j j = f (pts j) := diagHom_apply_self pts f
  simp only [hdiag, id]
  have hfx : f x = ∑ j, f x * (ρ j x : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hρ1, Complex.ofReal_one, mul_one]
  rw [hfx, ← Finset.sum_sub_distrib]
  calc ‖∑ j, (f (pts j) * (ρ j x : ℂ) - f x * (ρ j x : ℂ))‖
      ≤ ∑ j, ‖f (pts j) * (ρ j x : ℂ) - f x * (ρ j x : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, δ * ρ j x := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 j x)]
        rcases (hρ0 j x).eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ hpos.le
          have hx : x ∈ V (pts j) :=
            hρsub j (subset_tsupport _ (Function.mem_support.mpr hpos.ne'))
          have := Set.mem_iInter₂.mp hx f hf
          rw [norm_sub_rev]
          exact this.le
    _ = δ := by rw [← Finset.mul_sum, hρ1, mul_one]
