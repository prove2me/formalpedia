-- Prove2me | solution 1 for GlobalTheory.UnitaryGen.vec_mem
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:46:15.462529+00:00
-- url     : https://prove2.me/submissions/9ec49be7-89e9-45eb-af49-86762beda8ea

import Definitions.hex_bf.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTop
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Formalism.UG GlobalTheory.UnitaryGen
theorem solution {R : Type} [CommRing R] (s : R →+* R)
    (hs : ∀ x, s (s x) = x) {ζ : R} (hζ : ζ * s ζ = 1)
    (hζ1 : IsUnit (ζ - 1)) {n : ℕ} {d : Fin n → R}
    (hdu : ∀ k, IsUnit (d k)) (hd : ∀ k, s (d k) = d k) (v : Fin n → R)
    (hN : IsUnit (∑ k, s (v k) * d k * v k)) :
    vecMulVec v (fun k => s (v k) * d k) ∈ uAlg s (diagonal d) := by
  classical
  let N : R := ∑ k, s (v k) * d k * v k
  let a : R := ↑hN.unit⁻¹
  have hNa : N * a = 1 := by
    change (∑ k, s (v k) * d k * v k) * ↑hN.unit⁻¹ = 1
    simpa only [hN.unit_spec] using Units.mul_inv hN.unit
  have haN : a * N = 1 := by simpa [mul_comm] using hNa
  have hsN : s N = N := by
    dsimp [N]
    rw [map_sum]
    congr 1
    funext k
    simp only [map_mul, hs, hd]
    ring
  have hsa : s a = a := by
    apply hN.mul_left_cancel
    change N * s a = N * a
    rw [hNa]
    calc
      N * s a = s (N * a) := by rw [map_mul, hsN]
      _ = 1 := by rw [hNa, map_one]
  let P : Matrix (Fin n) (Fin n) R := vecMulVec v (fun k => s (v k) * d k)
  have hPP : P * P = N • P := by
    dsimp [P, N]
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rfl
  let E : Matrix (Fin n) (Fin n) R := a • P
  have hEE : E * E = E := by
    dsimp [E]
    rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, haN, mul_one]
  have hDE : cT s E * diagonal d = diagonal d * E := by
    ext i j
    simp [cT, E, P, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.vecMulVec_apply, hs, hd, hsa]
    ring
  have hmul (b c : R) : (b • E) * (c • E) = (b * c) • E := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hEE]
    exact smul_smul b c E
  let U : Matrix (Fin n) (Fin n) R := 1 + (ζ - 1) • E
  let V : Matrix (Fin n) (Fin n) R := 1 + (s ζ - 1) • E
  have hcoef : (ζ - 1) + (s ζ - 1) + (ζ - 1) * (s ζ - 1) = 0 := by
    linear_combination hζ
  have hUV : U * V = 1 := by
    dsimp [U, V]
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      hmul]
    calc
      1 + (s ζ - 1) • E + ((ζ - 1) • E + ((ζ - 1) * (s ζ - 1)) • E)
          = 1 + ((ζ - 1) + (s ζ - 1) + (ζ - 1) * (s ζ - 1)) • E := by module
      _ = 1 := by rw [hcoef]; simp
  have hVU : V * U = 1 := by
    dsimp [U, V]
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      hmul]
    calc
      1 + (ζ - 1) • E + ((s ζ - 1) • E + ((s ζ - 1) * (ζ - 1)) • E)
          = 1 + ((ζ - 1) + (s ζ - 1) + (ζ - 1) * (s ζ - 1)) • E := by
            rw [mul_comm (s ζ - 1) (ζ - 1)]
            module
      _ = 1 := by rw [hcoef]; simp
  let g : GL (Fin n) R := ⟨U, V, hUV, hVU⟩
  have hUD : cT s U * diagonal d = diagonal d * V := by
    have hct : cT s U = 1 + (s ζ - 1) • cT s E := by
      ext i j
      simp [U, cT, map_add, map_mul, map_sub, Matrix.one_apply, eq_comm]
    rw [hct, add_mul, one_mul, smul_mul, hDE]
    simp [V, mul_add]
  have hg : g ∈ UJ s (diagonal d) := by
    change cT s U * diagonal d * U = diagonal d
    rw [hUD, mul_assoc, hVU, mul_one]
  have hU : U ∈ uAlg s (diagonal d) :=
    Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have hb : (↑hζ1.unit⁻¹ : R) * (ζ - 1) = 1 := by
    simpa only [hζ1.unit_spec] using Units.inv_mul hζ1.unit
  have hE : E ∈ uAlg s (diagonal d) := by
    have hh := (uAlg s (diagonal d)).smul_mem
      ((uAlg s (diagonal d)).sub_mem hU (uAlg s (diagonal d)).one_mem) (↑hζ1.unit⁻¹ : R)
    have hUm : U - 1 = (ζ - 1) • E := by simp [U]
    simpa only [hUm, smul_smul, hb, one_smul] using hh
  have hNP : N • E = P := by
    dsimp [E]
    rw [smul_smul, hNa, one_smul]
  change P ∈ uAlg s (diagonal d)
  rw [← hNP]
  exact (uAlg s (diagonal d)).smul_mem hE N

#check solution
#print axioms solution
