-- Prove2me | solution 1 for coefOf_smul
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:33:31.684061+00:00
-- url     : https://prove2.me/submissions/0322d511-fda3-432c-8049-b77436d9b40c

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

theorem solution (a : ℝ) (d : ℂ) : coefOf k ((a : ℂ) * d) = (a : ℂ) • coefOf k d := by
  simp only [coefOf, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_mul, smul_add, mul_smul]
