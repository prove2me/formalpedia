-- Prove2me | solution 2 for coefOf_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:37.86421+00:00
-- url     : https://prove2.me/submissions/16962ba6-f59f-436e-9536-10df3f96389b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (a : ℝ) (d : ℂ) : coefOf k ((a : ℂ) * d) = (a : ℂ) • coefOf k d := by
  simp only [coefOf, re_ofReal_mul, im_ofReal_mul, ofReal_mul, smul_add, mul_smul]
