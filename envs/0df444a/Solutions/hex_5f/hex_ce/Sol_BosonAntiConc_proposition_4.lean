-- Prove2me | solution 1 for BosonAntiConc.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:43:59.557197+00:00
-- url     : https://prove2.me/submissions/21b93580-0dd8-427d-adc3-6ee16a77f930

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

theorem solution (m k : ℕ) (A : Op m k) (B : Op m (k + 1)) :
    (Aᴴ * lowerMap m k B).trace = ((raiseMap m k A)ᴴ * B).trace := by
  simp only [lowerMap, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

