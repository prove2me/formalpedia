-- Prove2me | solution 1 for Erdos910.Rudin.Chains.StepNum.run1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:24.388736+00:00
-- url     : https://prove2.me/submissions/098004f7-e78c-4dc8-94e0-5d7b199f9744

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn
theorem solution {x : ℝ} (hx : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)) :
    x * N - u ∈ Icc (1 : ℝ) m' := by
  have hN0 := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  have hu := hn.hu
  have hk := hn.hk
  rw [hn.hm']
  have a := mul_le_mul_of_nonneg_right hx.1 hN0.le
  have b := mul_le_mul_of_nonneg_right hx.2 hN0.le
  constructor <;> linarith
