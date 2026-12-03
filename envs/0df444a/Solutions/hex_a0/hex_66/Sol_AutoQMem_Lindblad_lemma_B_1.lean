-- Prove2me | solution 1 for AutoQMem.Lindblad.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:45.407183+00:00
-- url     : https://prove2.me/submissions/38cd3b14-a3f6-4e78-81de-b85c9f76b675

import Mathlib
import Definitions.hex_35.hex_6a.Def_AutoQMem_Lindblad_LogicalQubit_inVX
import Definitions.hex_0a.hex_2b.Def_AutoQMem_Lindblad_SyndromeLindbladian

open Matrix AutoQMem.Lindblad

set_option autoImplicit false
set_option maxHeartbeats 800000

private lemma p2m8654_pauliX_mul {n : ℕ} (u v : Fin n → ZMod 2) :
    pauliX u * pauliX v = pauliX (v + u) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, pauliX, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + v)]
  · simp [add_assoc]
  · intro b _ hb
    simp [hb]
  · simp

private lemma p2m8654_pauliX_commute {n : ℕ} (u v : Fin n → ZMod 2) :
    Commute (pauliX u) (pauliX v) := by
  change pauliX u * pauliX v = pauliX v * pauliX u
  simp only [p2m8654_pauliX_mul]
  rw [add_comm v u]

private lemma p2m8654_pauliZ_commute {n : ℕ} (u v : Fin n → ZMod 2) :
    Commute (pauliZ u) (pauliZ v) := by
  unfold pauliZ
  exact Matrix.commute_diagonal _ _

private lemma p2m8654_pauliXZ_commute {n : ℕ} (u v : Fin n → ZMod 2)
    (h : v ⬝ᵥ u = 0) : Commute (pauliX u) (pauliZ v) := by
  classical
  change pauliX u * pauliZ v = pauliZ v * pauliX u
  ext x y
  simp only [pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul, pauliX,
    Matrix.of_apply]
  by_cases hxy : x = y + u
  · subst x
    simp [dotProduct_add, h]
  · simp [hxy]

theorem solution {n' mX mZ : ℕ} (C : CSSCode (n' + 1) mX mZ)
    (Q : LogicalQubit C) :
    (∀ F ∈ C.alg, ∀ T : Op (n' + 1), (Q.inVX T ∨ Q.inVZ T) → F * T = T * F) ∧
    (∀ (ι : Type) [Fintype ι] (L : SyndromeLindbladian C ι) (t : ℝ), 0 ≤ t →
      ∀ T : Op (n' + 1), (Q.inVX T ∨ Q.inVZ T) →
        Complex.I • (L.ham t * T - T * L.ham t) = 0) := by
  classical
  have horth (a : Fin mX) (b : Fin mZ) : C.HZ b ⬝ᵥ C.HX a = 0 := by
    rw [dotProduct_comm]
    have h := congrArg
      (fun M : Matrix (Fin mX) (Fin mZ) (ZMod 2) => M a b) C.css
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, dotProduct]
      using h
  have hgen :
      ∀ F ∈ Set.range C.stabX ∪ Set.range C.stabZ,
      ∀ G ∈ Set.range C.stabX ∪ Set.range C.stabZ, Commute F G := by
    rintro F (⟨a, rfl⟩ | ⟨b, rfl⟩) G (⟨a', rfl⟩ | ⟨b', rfl⟩)
    · exact p2m8654_pauliX_commute _ _
    · exact p2m8654_pauliXZ_commute _ _ (horth a b')
    · exact (p2m8654_pauliXZ_commute _ _ (horth a' b)).symm
    · exact p2m8654_pauliZ_commute _ _
  have hcomm (F : Op (n' + 1)) (hF : F ∈ C.alg)
      (A : Op (n' + 1)) (hA : A ∈ C.alg) : Commute F A := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hA
    intro G hG
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hF
      (fun H hH => (hgen H hH G hG).symm)).symm
  have hX (F : Op (n' + 1)) (hF : F ∈ C.alg) :
      Commute (pauliX Q.lX) F := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hF
    rintro G (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact p2m8654_pauliX_commute _ _
    · exact p2m8654_pauliXZ_commute _ _ (congr_fun Q.commX b)
  have hZ (F : Op (n' + 1)) (hF : F ∈ C.alg) :
      Commute (pauliZ Q.lZ) F := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hF
    rintro G (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · apply Commute.symm
      apply p2m8654_pauliXZ_commute
      rw [dotProduct_comm]
      exact congr_fun Q.commZ a
    · exact p2m8654_pauliZ_commute _ _
  have hfirst :
      ∀ F ∈ C.alg, ∀ T : Op (n' + 1),
      (Q.inVX T ∨ Q.inVZ T) → F * T = T * F := by
    intro F hF T hT
    rcases hT with ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩
    · have hA' : A ∈ C.alg :=
        (Algebra.adjoin_mono (R := ℂ)
          (s := Set.range C.stabX)
          (t := Set.range C.stabX ∪ Set.range C.stabZ)
          Set.subset_union_left) hA
      exact ((hX F hF).symm.mul_right (hcomm F hF A hA')).eq
    · have hB' : B ∈ C.alg :=
        (Algebra.adjoin_mono (R := ℂ)
          (s := Set.range C.stabZ)
          (t := Set.range C.stabX ∪ Set.range C.stabZ)
          Set.subset_union_right) hB
      exact ((hZ F hF).symm.mul_right (hcomm F hF B hB')).eq
  refine ⟨hfirst, ?_⟩
  intro ι inst L t ht T hT
  have hc := hfirst (L.ham t) (L.ham_mem t ht).1 T hT
  rw [hc, sub_self, smul_zero]
