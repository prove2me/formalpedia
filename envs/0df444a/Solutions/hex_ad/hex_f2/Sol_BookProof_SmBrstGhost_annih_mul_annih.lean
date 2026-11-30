-- Prove2me | solution 1 for BookProof.SmBrstGhost.annih_mul_annih
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T13:34:35.416061+00:00
-- url     : https://prove2.me/submissions/ad3a511e-09a0-4cb8-849c-29dbb95b9172

-- Generated from ChapterSmBrstGhost.lean — solution of BookProof.SmBrstGhost.annih_mul_annih
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Theorems.hex_fd.hex_ea.Thm_BookProof_SmCar_car_annih_annih
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmBrstGhost




open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {N : ℕ} (p q : Fin N) :
    (annih p : Module.End ℂ (FermiFock N)) * annih q = -(annih q * annih p) := eq_neg_of_add_eq_zero_left (car_annih_annih p q)
