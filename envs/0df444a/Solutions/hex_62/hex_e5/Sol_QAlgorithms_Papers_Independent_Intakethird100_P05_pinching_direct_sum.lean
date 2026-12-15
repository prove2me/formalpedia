-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P05.pinching_direct_sum
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:25:20.099459+00:00
-- url     : https://prove2.me/submissions/661d7684-0e8c-4d8e-bb51-b68e192d415c

import Definitions.hex_98.hex_61.Def_QAlgorithms_Papers_Independent_Intakethird100_P05

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Filter Topology QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P60 (Mat copies)
open QAlgorithms.Papers.Independent.Dependency50.P35 (directSum)
open QAlgorithms.Papers.Independent.Intakethird100.P05

attribute [local instance] Classical.propDecidable Classical.decEq

namespace PDSHelp

def toV {J : Type} [Fintype J] (M : Mat J) : EuclideanSpace ℂ (J × J) :=
  WithLp.toLp 2 (fun ij : J × J => M ij.1 ij.2)

lemma matrixOfHS_toV {J : Type} [Fintype J] (M : Mat J) : matrixOfHS (toV M) = M := by
  ext i j; rfl

lemma toV_matrixOfHS {J : Type} [Fintype J] (v : EuclideanSpace ℂ (J × J)) :
    toV (matrixOfHS v) = v := by
  rfl

lemma mem_comm_iff {J : Type} [Fintype J] [DecidableEq J] (C : Mat J) (M : Mat J) :
    toV M ∈ commutantHS C ↔ (C * M = M * C ∧ Cᴴ * M = M * Cᴴ) := by
  unfold commutantHS
  rw [Submodule.mem_comap, matrixOfHS_toV]
  simp [Subalgebra.mem_centralizer_iff]

lemma dsum_mul {J : Type} [Fintype J] (A B C D : Mat J) :
    directSum A B * directSum C D = directSum (A * C) (B * D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [directSum, Matrix.mul_apply, Fintype.sum_sum_type]

lemma dsum_conjTranspose {J : Type} [Fintype J] (A B : Mat J) :
    (directSum A B)ᴴ = directSum Aᴴ Bᴴ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [directSum, Matrix.conjTranspose_apply]

def blk11 {J : Type} (Z : Mat (J ⊕ J)) : Mat J := fun i j => Z (Sum.inl i) (Sum.inl j)
def blk22 {J : Type} (Z : Mat (J ⊕ J)) : Mat J := fun i j => Z (Sum.inr i) (Sum.inr j)

lemma comm_blocks {J : Type} [Fintype J] (C D : Mat J) (Z : Mat (J ⊕ J))
    (h : directSum C D * Z = Z * directSum C D) :
    C * blk11 Z = blk11 Z * C ∧ D * blk22 Z = blk22 Z * D := by
  constructor
  · ext i j
    have := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    simpa [directSum, Matrix.mul_apply, Fintype.sum_sum_type, blk11] using this
  · ext i j
    have := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
    simpa [directSum, Matrix.mul_apply, Fintype.sum_sum_type, blk22] using this

lemma inner_dsum {J : Type} [Fintype J] (M1 M2 : Mat J) (Z : Mat (J ⊕ J)) :
    inner ℂ (toV (directSum M1 M2)) (toV Z) =
      inner ℂ (toV M1) (toV (blk11 Z)) + inner ℂ (toV M2) (toV (blk22 Z)) := by
  simp [toV, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, directSum,
    blk11, blk22]

end PDSHelp

open PDSHelp in
theorem solution {I : Type} [Fintype I] [DecidableEq I] (A B C D : Mat I) :
    algebraPinch (directSum C D) (directSum A B) =
      directSum (algebraPinch C A) (algebraPinch D B) := by
  have key : ∀ (C : Mat I) (A : Mat I),
      algebraPinch C A = matrixOfHS ((commutantHS C).starProjection (toV A)) := fun _ _ => rfl
  rw [key C, key D]
  set PA := (commutantHS C).starProjection (toV A) with hPA
  set PB := (commutantHS D).starProjection (toV B) with hPB
  have hPAm : toV (matrixOfHS PA) ∈ commutantHS C := by
    rw [toV_matrixOfHS]; exact Submodule.starProjection_apply_mem _ _
  have hPBm : toV (matrixOfHS PB) ∈ commutantHS D := by
    rw [toV_matrixOfHS]; exact Submodule.starProjection_apply_mem _ _
  rw [mem_comm_iff] at hPAm hPBm
  have hmem : toV (directSum (matrixOfHS PA) (matrixOfHS PB)) ∈ commutantHS (directSum C D) := by
    rw [mem_comm_iff, dsum_conjTranspose, dsum_mul, dsum_mul, dsum_mul, dsum_mul,
      hPAm.1, hPAm.2, hPBm.1, hPBm.2]
    exact ⟨rfl, rfl⟩
  have := Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := toV (directSum A B)) hmem ?_
  · change matrixOfHS ((commutantHS (directSum C D)).starProjection (toV (directSum A B))) = _
    rw [this, matrixOfHS_toV]
  · intro w hw
    rw [← toV_matrixOfHS w] at hw ⊢
    rw [mem_comm_iff] at hw
    obtain ⟨h1, h2⟩ := comm_blocks C D _ hw.1
    rw [dsum_conjTranspose] at hw
    obtain ⟨h3, h4⟩ := comm_blocks Cᴴ Dᴴ _ hw.2
    have e : toV (directSum A B) - toV (directSum (matrixOfHS PA) (matrixOfHS PB)) =
        toV (directSum (A - matrixOfHS PA) (B - matrixOfHS PB)) := by
      ext ij; rcases ij with ⟨i | i, j | j⟩ <;> simp [toV, directSum]
    rw [e, inner_dsum]
    have hA : toV (blk11 (matrixOfHS w)) ∈ commutantHS C := (mem_comm_iff _ _).2 ⟨h1, h3⟩
    have hB : toV (blk22 (matrixOfHS w)) ∈ commutantHS D := (mem_comm_iff _ _).2 ⟨h2, h4⟩
    have eA : toV (A - matrixOfHS PA) = toV A - PA := by
      ext ij; simp [toV, matrixOfHS]
    have eB : toV (B - matrixOfHS PB) = toV B - PB := by
      ext ij; simp [toV, matrixOfHS]
    rw [eA, eB, Submodule.inner_left_of_mem_orthogonal hA
        (Submodule.sub_starProjection_mem_orthogonal _),
      Submodule.inner_left_of_mem_orthogonal hB (Submodule.sub_starProjection_mem_orthogonal _),
      add_zero]
