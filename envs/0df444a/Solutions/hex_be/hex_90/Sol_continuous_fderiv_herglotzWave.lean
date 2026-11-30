-- Prove2me | solution 1 for continuous_fderiv_herglotzWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:34:12.977303+00:00
-- url     : https://prove2.me/submissions/b6df35bd-ada4-4c35-9f41-a0c87aac0dd3

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_5b.hex_bb.Thm_circPos_apply
public import Theorems.hex_cd.hex_92.Thm_fderiv_herglotzWave_apply
public import Theorems.hex_07.hex_d5.Thm_hasFDerivAt_herglotzDir


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) :
    Continuous (fun p : ℂ × ℂ => fderiv ℝ (herglotzWave k a) p.1 p.2) := by
  have hD : Continuous (herglotzDir k a) :=
    continuous_iff_continuousAt.2 fun z => (hasFDerivAt_herglotzDir k a z).continuousAt
  simp only [fderiv_herglotzWave_apply, herglotzVec, circPos_apply]
  have h1 : Continuous fun z => circCoeff ((0 : ℕ) + 1 : ℤ) (herglotzDir k a z) :=
    (circCoeff _).continuous.comp hD
  have h2 : Continuous fun z => circCoeff (-1) (herglotzDir k a z) :=
    (circCoeff _).continuous.comp hD
  fun_prop
