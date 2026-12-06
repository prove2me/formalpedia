-- Prove2me | solution 1 for GlobalTheory.VMetric.log_det_dualGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:23.298549+00:00
-- url     : https://prove2.me/submissions/dc98dadb-eeac-4357-b8ed-75313051a48f

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_9e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDualMetricIsometric
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.VMetric
namespace GlobalTheory.VMetric
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    (hG : G.PosDef) : Real.log (dualGram G).det.re = -Real.log G.det.re := by
  have e : G.det = (G.det.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.pos_iff.1 hG.det_pos).2.symm)
  rw [dualGram, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', e,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re, Real.log_inv]
end GlobalTheory.VMetric
