-- Prove2me | solution 1 for BookProof.SmBrstGhost.annih_mul_creat
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T13:34:32.630819+00:00
-- url     : https://prove2.me/submissions/289e6182-d88b-4761-9ff9-ec6d58725033

-- Generated from ChapterSmBrstGhost.lean — solution of BookProof.SmBrstGhost.annih_mul_creat
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Theorems.hex_f6.hex_83.Thm_BookProof_SmCar_car_annih_creat_of_ne
import Theorems.hex_f5.hex_b5.Thm_BookProof_SmCar_car_annih_creat_self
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
    (annih p : Module.End ℂ (FermiFock N)) * creat q
      = (if p = q then 1 else 0) - creat q * annih p := by

  by_cases h : p = q
  · subst h
    rw [if_pos rfl]
    exact eq_sub_of_add_eq (car_annih_creat_self p)
  · rw [if_neg h]
    exact eq_sub_of_add_eq (car_annih_creat_of_ne h)
