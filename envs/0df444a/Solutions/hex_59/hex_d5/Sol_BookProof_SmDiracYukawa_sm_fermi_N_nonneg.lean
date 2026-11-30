-- Prove2me | solution 1 for BookProof.SmDiracYukawa.sm_fermi_N_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:07:03.026642+00:00
-- url     : https://prove2.me/submissions/aa74b5ab-a05f-4ceb-92da-5e730d56b508

-- Generated from ChapterSmDiracYukawa.lean — solution of BookProof.SmDiracYukawa.sm_fermi_N_nonneg
import Mathlib
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Theorems.hex_be.hex_e7.Thm_BookProof_SmDiracYukawa_sm_fermi_N_ge_one
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmDiracYukawa




open Finset Matrix
open BookProof.SmCar BookProof.FarisLavine

variable {n : ℕ}

noncomputable section

variable {n : ℕ}
variable {hD M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} {om : Fin n → ℝ} {c0 : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) (x : fullDom n) :
    0 ≤ quadForm (onFull (smFermiN om c0)) x := le_trans (by positivity) (sm_fermi_N_ge_one hom hc0 x)
