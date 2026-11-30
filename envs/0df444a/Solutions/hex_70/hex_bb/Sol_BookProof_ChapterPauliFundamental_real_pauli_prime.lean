-- Prove2me | solution 1 for BookProof.ChapterPauliFundamental.real_pauli_prime
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:36:34.693654+00:00
-- url     : https://prove2.me/submissions/5b4ceaec-be72-44cb-be05-8f78479872d8

-- Generated from ChapterPauliFundamental.lean — solution of BookProof.ChapterPauliFundamental.real_pauli'
import Mathlib
import Definitions.hex_d9.hex_a6.Def_ChapterPauliFundamental
import Theorems.hex_ec.hex_5b.Thm_BookProof_ChapterPauliFundamental_pauliFundamental
import Theorems.hex_3d.hex_dd.Thm_BookProof_ChapterA3_real_pauli
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_96.hex_28.Def_ChapterGammaCommutant
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
open BookProof.ChapterPauliFundamental



open Matrix Finset


open BookProof.ChapterA3 BookProof.ChapterGammaCommutant

variable {A : Fin 4 → M4}

set_option maxHeartbeats 1000000 in
theorem solution (α β : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hα : IsCliffordR α) (hβ : IsCliffordR β) :
    ∃ S : Matrix (Fin 4) (Fin 4) ℝ, |S.det| = 1 ∧ (∀ μ, β μ = S * α μ * S⁻¹) ∧
      (∀ S' : Matrix (Fin 4) (Fin 4) ℝ, |S'.det| = 1 → (∀ μ, β μ = S' * α μ * S'⁻¹) →
        S' = S ∨ S' = -S) := real_pauli pauliFundamental α β hα hβ
