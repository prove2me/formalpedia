-- Prove2me | solution 1 for HKOT23.FiniteSampler.coherent_seeded_product_clean
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:05:26.765951+00:00
-- url     : https://prove2.me/submissions/5cf205db-91f6-496e-b03f-ca54dfb88e0b

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

namespace HKOT23.FiniteSampler

private noncomputable def seedBlock {S X : Type*} (A : S → Matrix X X ℂ) :
    Matrix (S × X) (S × X) ℂ :=
  fun i j => open Classical in if i.1 = j.1 then A j.1 i.2 j.2 else 0

private theorem seedBlock_mul {S X : Type*} [Fintype S] [Fintype X]
    (A B : S → Matrix X X ℂ) :
    seedBlock A * seedBlock B = seedBlock (fun r => A r * B r) := by
  classical
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have H (s : S) (x : X) :
      seedBlock A i (s,x) * seedBlock B (s,x) j =
        if s = j.1 then if i.1 = j.1 then A j.1 i.2 x * B j.1 x j.2 else 0 else 0 := by
    by_cases h : s = j.1
    · subst s; simp [seedBlock,ite_mul]
    · simp [seedBlock,h]
  simp_rw [H]
  rw [show (∑ s : S, ∑ x : X,
    if s = j.1 then (if i.1 = j.1 then A j.1 i.2 x * B j.1 x j.2 else 0) else 0) =
      (∑ x : X, if i.1 = j.1 then A j.1 i.2 x * B j.1 x j.2 else 0) by
        rw [Finset.sum_comm]; simp]
  by_cases h : i.1 = j.1 <;> simp [seedBlock,h,Matrix.mul_apply]

private noncomputable def hasCleanAction {Y Z : Type*} (z0 : Z)
    (K : Matrix (Y × Z) (Y × Z) ℂ) (A : Matrix Y Y ℂ) : Prop :=
  ∀ y x a, K (y,a) (x,z0) = open Classical in if a=z0 then A y x else 0

private theorem clean_mul {Y Z : Type*} [Fintype Y] [Fintype Z] (zero : Z)
    (U V : Matrix (Y × Z) (Y × Z) ℂ) (A B : Matrix Y Y ℂ)
    (hu : hasCleanAction zero U A) (hv : hasCleanAction zero V B) :
    hasCleanAction zero (U*V) (A*B) := by
  classical
  intro y x a
  change _ = if a=zero then _ else 0
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have inner (j : Y) :
      (∑ z : Z, U (y,a) (j,z) * V (j,z) (x,zero)) = U (y,a) (j,zero)*B j x := by
    refine Finset.sum_eq_single zero ?_ ?_ |>.trans ?_
    · intro z _ hne
      rw [hv j x z,if_neg hne,mul_zero]
    · simp
    · rw [hv j x zero,if_pos rfl]
  simp_rw [inner,hu y _ a]
  by_cases h : a = zero <;> simp [h,Matrix.mul_apply]

open Classical in
theorem _root_.solution {S X Z : Type*} [Fintype S] [Fintype X] [Fintype Z]
    (zero : Z) (l : List ((S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ))
    (h : ∀ (T : (S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ),
      T ∈ l → ∀ r r' x y a,
        T.2 ((r',y),a) ((r,x),zero) =
          if r'=r ∧ a=zero then T.1 r y x else 0) :
    ∀ r r' x y a,
      (l.map Prod.snd).reverse.prod ((r',y),a) ((r,x),zero) =
        if r'=r ∧ a=zero then ((l.map fun T : (S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ => T.1 r).reverse.prod) y x else 0 := by
  classical
  have H : hasCleanAction zero (l.map Prod.snd).reverse.prod
      (seedBlock fun r => (l.map fun T : (S → Matrix X X ℂ) × Matrix ((S × X) × Z) ((S × X) × Z) ℂ => T.1 r).reverse.prod) := by
    induction l with
    | nil =>
      rintro ⟨r,y⟩ ⟨s,x⟩ a
      change (1 : Matrix ((S × X) × Z) ((S × X) × Z) ℂ) ((r,y),a) ((s,x),zero) = _
      by_cases hg : a = zero <;> by_cases hs : r = s <;>
        simp [hasCleanAction,seedBlock,Matrix.one_apply,hg,hs,Prod.mk.injEq]
    | cons T l ih =>
      have hT : hasCleanAction zero T.2 (seedBlock T.1) := by
        rintro ⟨r',y⟩ ⟨r,x⟩ a
        have E := h T (by simp) r r' x y a
        by_cases sh : r'=r <;> by_cases ah : a=zero <;>
          simpa [hasCleanAction,seedBlock,sh,ah] using E
      have hh := clean_mul zero _ _ _ _ (ih (fun T hT => h T (List.mem_cons_of_mem _ hT))) hT
      simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      rw [← seedBlock_mul]
      exact hh
  intro r r' x y a
  have E := H (r',y) (r,x) a
  by_cases hR : r'=r <;> by_cases hA : a=zero <;>
    simpa [hasCleanAction,seedBlock,hR,hA] using E

end HKOT23.FiniteSampler
