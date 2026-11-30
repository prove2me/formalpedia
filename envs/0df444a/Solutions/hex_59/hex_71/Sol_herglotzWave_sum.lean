-- Prove2me | solution 1 for herglotzWave_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:50.198932+00:00
-- url     : https://prove2.me/submissions/01c7796d-7c97-45d1-9871-29789adc1277

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_b2.hex_f5.Thm_herglotzDir_sum

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z : ℂ) :
    herglotzWave k (∑ i, c i • a i) z = ∑ i, c i * herglotzWave k (a i) z := by
  simp only [herglotzWave, herglotzDir_sum, map_sum, map_smul, smul_eq_mul]
