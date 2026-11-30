-- Prove2me | solution 1 for BookProof.SmGaugeConnection.diracGaugeField_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:11:10.402616+00:00
-- url     : https://prove2.me/submissions/0617d9fe-ea9f-412b-847d-2f514e6f19bc

-- Generated from ChapterSmGaugeConnection.lean — solution of BookProof.SmGaugeConnection.diracGaugeField_symmetric
import Mathlib
import Definitions.hex_53.hex_7e.Def_ChapterSmGaugeConnection
import Theorems.hex_c3.hex_a5.Thm_BookProof_SmGaugeConnection_diracGaugeMat_conjTranspose
import Theorems.hex_f4.hex_11.Thm_BookProof_SmCar_fermiBilin_symmetric
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Definitions.hex_b9.hex_b6.Def_ChapterCPTHamiltonian
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
import Definitions.hex_1d.hex_45.Def_ChapterSmDiracSpinor
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmGaugeConnection




open Matrix Kronecker
open BookProof.YangMillsSU3 BookProof.ChapterCPTHamiltonian BookProof.SmCar
open BookProof.SmDiracYukawa BookProof.SmDiracSpinor BookProof.FarisLavine

noncomputable section

variable {N d : ℕ}

variable {N d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {k : Fin 3 → ℝ} {m1 m2 g : ℝ}
    {T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ} {A : Fin 8 → Fin 3 → ℝ} (hT : ∀ a, (T a)ᴴ = T a)
    (psi phi : FermiFock 12) :
    (inner ℂ (diracGaugeField k m1 m2 g T A psi) phi : ℂ)
      = inner ℂ psi (diracGaugeField k m1 m2 g T A phi) := by

  refine fermiBilin_symmetric ?_ psi phi
  rw [Matrix.conjTranspose_reindex, diracGaugeMat_conjTranspose hT]
