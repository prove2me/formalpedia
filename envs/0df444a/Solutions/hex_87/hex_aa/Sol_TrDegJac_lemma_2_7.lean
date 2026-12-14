-- Prove2me | solution 1 for TrDegJac.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:28:23.941308+00:00
-- url     : https://prove2.me/submissions/0606b3a0-bba5-4371-b058-c6dd9c8a76f7

import Mathlib
import Definitions.hex_37.hex_ab.Def_TrDegJac_IsMaxAlgIndep
import Definitions.hex_2f.hex_ef.Def_TrDegJac_trDeg

set_option autoImplicit false

open TrDegJac

theorem solution {F : Type*} [Field F] {n : ℕ} :
    (∀ S : Set (MvPolynomial (Fin n) F),
        IsTranscendenceBasis F ((↑) : S → MvPolynomial (Fin n) F) → S.encard = n) ∧
      ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) F) (S : Finset (Fin m)),
        IsMaxAlgIndep f S → S.card = trDeg f := by
  constructor
  · intro S hS
    have h1 : Cardinal.mk S = Algebra.trdeg F (MvPolynomial (Fin n) F) := hS.cardinalMk_eq_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at h1
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast] at h1
    rw [Set.encard, ENat.card, h1, Cardinal.toENat_nat]
  · intro m f S hS
    obtain ⟨hSi, hSmax⟩ := hS
    classical
    let M := AlgebraicIndependent.matroid F (MvPolynomial (Fin n) F)
    -- injectivity on independent index sets
    have hinj : ∀ T : Finset (Fin m), AlgebraicIndependent F (fun i : T => f i) →
        Set.InjOn f (T : Set (Fin m)) := by
      intro T hT a ha b hb hab
      have := hT.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
      exact congrArg Subtype.val this
    have hind : ∀ T : Finset (Fin m), AlgebraicIndependent F (fun i : T => f i) →
        M.Indep (f '' (T : Set (Fin m))) := by
      intro T hT
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact (algebraicIndependent_image (hinj T hT)).mp hT
    have hbasis : M.IsBasis (f '' (S : Set (Fin m))) (Set.range f) := by
      refine (hind S hSi).isBasis_of_forall_insert (Set.image_subset_range _ _) ?_
      rintro e ⟨⟨j, rfl⟩, hjS⟩
      refine ⟨?_, by rw [AlgebraicIndependent.matroid_e]; exact Set.subset_univ _⟩
      intro hindj
      have hjnot : j ∉ S := fun hj => hjS ⟨j, hj, rfl⟩
      apply hSmax (insert j S) (Finset.ssubset_insert hjnot)
      have hinjT : Set.InjOn f ((insert j S : Finset (Fin m)) : Set (Fin m)) := by
        rw [Finset.coe_insert, Set.injOn_insert (by simpa using hjnot)]
        exact ⟨hinj S hSi, hjS⟩
      refine (algebraicIndependent_image hinjT).mpr ?_
      have himg : f '' ((insert j S : Finset (Fin m)) : Set (Fin m)) =
          insert (f j) (f '' (S : Set (Fin m))) := by
        rw [Finset.coe_insert, Set.image_insert_eq]
      rw [himg]
      exact hindj
    have hbound : ∀ T : Finset (Fin m), AlgebraicIndependent F (fun i : T => f i) →
        T.card ≤ S.card := by
      intro T hT
      have h1 := (hind T hT).encard_le_eRk_of_subset (Set.image_subset_range f (T : Set (Fin m)))
      rw [← hbasis.encard_eq_eRk, (hinj T hT).encard_image, (hinj S hSi).encard_image,
        Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    have hgreat : IsGreatest {k : ℕ | ∃ T : Finset (Fin m), T.card = k ∧
        AlgebraicIndependent F (fun i : T => f i)} S.card := by
      refine ⟨⟨S, rfl, hSi⟩, ?_⟩
      rintro k ⟨T, rfl, hT⟩
      exact hbound T hT
    exact hgreat.csSup_eq.symm
