-- Prove2me | solution 1 for BookProof.SmBrstGhost.creat_mul_creat
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T13:34:33.866462+00:00
-- url     : https://prove2.me/submissions/4616d7a0-40f8-4b1f-8a4a-10d55663097c

-- Generated from ChapterSmBrstGhost.lean — solution of BookProof.SmBrstGhost.creat_mul_creat
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Theorems.hex_0c.hex_cc.Thm_BookProof_SmCar_car_creat_creat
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
    (creat p : Module.End ℂ (FermiFock N)) * creat q = -(creat q * creat p) := eq_neg_of_add_eq_zero_left (car_creat_creat p q)
