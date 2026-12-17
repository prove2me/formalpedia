-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:34:42.579612+00:00
-- url     : https://prove2.me/submissions/70b13705-1598-45ac-b564-b22f90d1231e

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor
open Matrix

namespace QuantumCycleColoring.FourColor.L47

lemma ptraceA_kron_one_mul {d : Type} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ)
    (P : Matrix (d × d) (d × d) ℂ) :
    ptraceA ((X ⊗ₖ (1 : Matrix d d ℂ)) * P) =
      Matrix.of fun j j' => ∑ i, ∑ k, X i k * P (k, j) (i, j') := by
  ext j j'
  simp [ptraceA, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

lemma ptraceB_one_kron_mul {d : Type} [Fintype d] [DecidableEq d] (Y : Matrix d d ℂ)
    (P : Matrix (d × d) (d × d) ℂ) :
    ptraceB (((1 : Matrix d d ℂ) ⊗ₖ Y) * P) =
      Matrix.of fun i i' => ∑ j, ∑ l, Y j l * P (i, l) (i', j) := by
  ext i i'
  simp [ptraceB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

lemma sum8 {d : Type} [Fintype d] (f : d → d → d → d → d → d → d → d → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ h, ∑ k, ∑ l, f a b c e g h k l) =
      ∑ t : d × d × d × d × d × d × d × d,
        f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- The permutation of the eight summation indices matching the two expansions. -/
def perm8 (d : Type) : (d × d × d × d × d × d × d × d) ≃ (d × d × d × d × d × d × d × d) where
  toFun t := (t.2.2.2.2.2.2.2, t.2.2.2.2.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.1, t.1,
    t.2.2.1)
  invFun s := (s.2.2.2.2.2.2.1, s.2.2.1, s.2.2.2.2.2.2.2, s.2.2.2.1, s.2.1, s.2.2.2.2.2.1,
    s.2.2.2.2.1, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

end QuantumCycleColoring.FourColor.L47

open QuantumCycleColoring.FourColor.L47

theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) :
    let Ψ : d × d → ℂ := vecM (conjM Λ)
    let ρ : Matrix d d ℂ := ptraceA (ketBra Ψ)
    let ρbar : Matrix d d ℂ := ptraceB (ketBra Ψ)
    ((mass Λ P : ℂ) = Matrix.trace (P * (ρ ⊗ₖ ρbar))) ∧
    ((energy Λ P : ℂ) = Matrix.trace ((P ⊗ₖ P) *
      Matrix.reindex (regAssoc d) (regAssoc d) ((ρ ⊗ₖ ketBra Ψ) ⊗ₖ ρbar))) := by
  intro Ψ ρ ρbar
  have hH : ∀ i j, star (Λ i j) = Λ j i := fun i j => hΛ.isHermitian.apply j i
  have hPH : ∀ p p', star (P p p') = P p' p := fun p p' => hP.isHermitian.apply p' p
  have hρ : ρ = Λ * Λ := by
    ext j j'
    simp only [ρ, Ψ, ptraceA, ketBra, vecM, conjM, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.map_apply, Pi.star_apply, hH]
  have hρbar : ρbar = conjM Λ * conjM Λ := by
    ext i i'
    simp only [ρbar, Ψ, ptraceB, ketBra, vecM, conjM, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.map_apply, Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hH j i']
  have hΛH : Λᴴ = Λ := hΛ.isHermitian.eq
  have hcH : (conjM Λ)ᴴ = conjM Λ := by
    ext i j
    simp only [conjM, Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    exact (hH i j).symm
  have hPH' : Pᴴ = P := hP.isHermitian.eq
  constructor
  · -- the mass
    rw [hρ, hρbar]
    unfold mass
    apply Complex.conj_eq_iff_re.mp
    have hXH : ((Λ * Λ) ⊗ₖ (conjM Λ * conjM Λ))ᴴ = (Λ * Λ) ⊗ₖ (conjM Λ * conjM Λ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hΛH, hcH]
    change star (Matrix.trace (P * ((Λ * Λ) ⊗ₖ (conjM Λ * conjM Λ)))) = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hXH, hPH', Matrix.trace_mul_comm]
  · -- the energy
    have hL2H : (Λ * Λ)ᴴ = Λ * Λ := by rw [Matrix.conjTranspose_mul, hΛH]
    have hL2bH : (conjM Λ * conjM Λ)ᴴ = conjM Λ * conjM Λ := by
      rw [Matrix.conjTranspose_mul, hcH]
    have hL2 : ∀ i k, star ((Λ * Λ) i k) = (Λ * Λ) k i := fun i k => by
      have := congrFun (congrFun hL2H k) i
      rwa [Matrix.conjTranspose_apply] at this
    have hL2b : ∀ i k, star ((conjM Λ * conjM Λ) i k) = (conjM Λ * conjM Λ) k i := fun i k => by
      have := congrFun (congrFun hL2bH k) i
      rwa [Matrix.conjTranspose_apply] at this
    have hT : Matrix.trace (Λ * energyA Λ P * Λ * energyB Λ P) =
        Matrix.trace ((P ⊗ₖ P) *
          Matrix.reindex (regAssoc d) (regAssoc d) ((ρ ⊗ₖ ketBra Ψ) ⊗ₖ ρbar)) := by
      rw [hρ, hρbar]
      unfold energyA energyB
      rw [ptraceA_kron_one_mul, ptraceB_one_kron_mul]
      generalize Λ * Λ = L2
      generalize conjM Λ * conjM Λ = L2b
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.reindex_apply,
        Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, regAssoc,
        Equiv.coe_fn_symm_mk, ketBra, Matrix.vecMulVec_apply]
      rw [sum8, sum8]
      refine Fintype.sum_equiv (perm8 d) _ _ (fun t => ?_)
      simp only [perm8, Equiv.coe_fn_mk, Ψ, vecM, conjM, Matrix.map_apply, Pi.star_apply, hH]
      ring
    have hA : (energyA Λ P)ᴴ = energyA Λ P := by
      unfold energyA
      rw [ptraceA_kron_one_mul]
      ext j j'
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.of_apply, star_sum,
        star_mul', hL2, hPH]
      rw [Finset.sum_comm]
    have hB : (energyB Λ P)ᴴ = energyB Λ P := by
      unfold energyB
      rw [ptraceB_one_kron_mul]
      ext i i'
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', hL2b, hPH]
      rw [Finset.sum_comm]
    rw [← hT]
    unfold energy
    apply Complex.conj_eq_iff_re.mp
    change star (Matrix.trace (Λ * energyA Λ P * Λ * energyB Λ P)) = _
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hA, hB, hΛH]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
