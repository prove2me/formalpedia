-- Prove2me | solution 1 for BookProof.SmCar.fermiEnergy_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:06:47.545953+00:00
-- url     : https://prove2.me/submissions/36d17c1f-1a23-487d-8a4f-fabfeaf13c14

-- Generated from ChapterSmCarAlgebra.lean — solution of BookProof.SmCar.fermiEnergy_apply
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Theorems.hex_63.hex_20.Thm_BookProof_SmCar_sum_apply_fock
import Theorems.hex_84.hex_c0.Thm_BookProof_SmCar_smul_apply_fock
import Theorems.hex_aa.hex_06.Thm_BookProof_SmCar_occupation_apply
import Theorems.hex_1c.hex_82.Thm_BookProof_SmCar_fermiEnergy_eq_sum
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.SmCar




open Finset

variable {n : ℕ}

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (m : Fin n → ℝ) (ψ : FermiFock n) (S : Finset (Fin n)) :
    (fermiEnergy m ψ) S = ((∑ i ∈ S, m i : ℝ) : ℂ) * ψ S := by

  rw [fermiEnergy_eq_sum]
  have hsum : (∑ i : Fin n, (m i : ℂ) • creat i (annih i ψ)) S
      = ∑ i : Fin n, ((m i : ℂ) * (if i ∈ S then ψ S else 0)) := by
    rw [sum_apply_fock]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_apply_fock, occupation_apply]
  rw [hsum]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
    show (m i : ℂ) * (if i ∈ S then ψ S else 0)
      = (if i ∈ S then (m i : ℂ) else 0) * ψ S by split <;> ring)]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Complex.ofReal_sum]
