-- Prove2me | solution 1 for BookProof.SmCar.norm_fermiBilin_le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:56:26.762951+00:00
-- url     : https://prove2.me/submissions/331f43fc-e269-4b9e-9b53-2204e2faaf60

-- Generated from ChapterSmCarAlgebra.lean — solution of BookProof.SmCar.norm_fermiBilin_le
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Theorems.hex_71.hex_f6.Thm_BookProof_SmCar_norm_annih_le
import Theorems.hex_d2.hex_fb.Thm_BookProof_SmCar_norm_creat_le
import Theorems.hex_ae.hex_ec.Thm_BookProof_SmCar_fermiBilin_apply
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.SmCar




open Finset

variable {n : ℕ}

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (h : Matrix (Fin n) (Fin n) ℂ) (ψ : FermiFock n) :
    ‖fermiBilin h ψ‖ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖h i j‖) * ‖ψ‖ := by

  rw [fermiBilin_apply]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact le_trans (norm_creat_le i _) (norm_annih_le j ψ)
