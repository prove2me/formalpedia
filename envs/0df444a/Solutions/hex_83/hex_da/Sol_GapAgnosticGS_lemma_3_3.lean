-- Prove2me | solution 1 for GapAgnosticGS.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:22.279346+00:00
-- url     : https://prove2.me/submissions/5ca44292-16ec-419c-bdb6-52abfbc7d223

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms
open scoped BigOperators InnerProductSpace ComplexConjugate

theorem solution {n : ℕ} {R : Type} [Fintype R] [DecidableEq R] (e : Fin n ↪ R)
    (ϕ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    let ϕconj : Fin n → EuclideanSpace ℂ R := fun j =>
      ∑ i : Fin n, (starRingEnd ℂ) (ϕ j i) • ket (e i)
    ((Real.sqrt n)⁻¹ : ℂ) • ∑ i : Fin n, tensorVec (ket (e i)) (ket i) =
      ((Real.sqrt n)⁻¹ : ℂ) • ∑ j : Fin n, tensorVec (ϕconj j) (ϕ j) := by
  classical
  dsimp only
  have hc (i : Fin n) :
      ∑ j : Fin n, (starRingEnd ℂ) (ϕ j i) • ϕ j = ket i := by
    simpa [ket, EuclideanSpace.inner_single_right] using ϕ.sum_repr' (ket i)
  congr 1
  ext x
  simp only [tensorVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.toLp_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v x.2) (hc i)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at he
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ac_rfl
