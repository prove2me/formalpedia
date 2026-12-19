-- Prove2me | solution 1 for CVQKD.Discrete.inner_inverseKet
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:45.335595+00:00
-- url     : https://prove2.me/submissions/46ad32c6-5546-462b-9094-ba39133769e3

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section

section
/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

private theorem inverseWeight_entry {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (i j k : ℕ) :
    inverseWeight d w g j k * raiseCoeff (-w) i k =
      (Real.exp g : ℂ) * (factorEntry d w i k * conj (factorEntry d w j k)) := by
  have hs : ((Real.sqrt d : ℂ) ^ (k + 1)) ^ 2 = (d : ℂ) ^ (k + 1) := by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt hd.pos.le]
  simp only [inverseWeight, factorEntry, map_mul, map_pow, Complex.conj_ofReal]
  rw [← hs]
  ring
end CVQKD.Discrete
end

/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) {m : ℕ} (i j : Fin m) :
    inner ℂ (oneModeBasis i.val) (inverseKet d w g j.val) =
      (Real.exp g : ℂ) * ∑ k : Fin m, factorEntry d w i.val k.val *
        conj (factorEntry d w j.val k.val) := by
  simp only [inverseKet, inner_sum, inner_smul_right, inner_raisedKet, inverseWeight_entry hd]
  rw [Fin.sum_univ_eq_sum_range (fun k => factorEntry d w i.val k *
    conj (factorEntry d w j.val k)), ← Finset.mul_sum]
  congr 1
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro k _ h
  have hj : ¬ k ≤ j.val := by simp only [Finset.mem_range] at h; omega
  simp [factorEntry, raiseCoeff, hj]
