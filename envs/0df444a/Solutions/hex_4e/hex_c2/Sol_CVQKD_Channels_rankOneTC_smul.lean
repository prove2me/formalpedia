-- Prove2me | solution 1 for CVQKD.Channels.rankOneTC_smul
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:10.070573+00:00
-- url     : https://prove2.me/submissions/091c4ef7-8f38-4ff0-9d43-9bdfa7d307e7

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section

/-! Narrow finite algebra and auxiliary bounds for the direct source action. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open CVQKD
open CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (c d : ℂ) (x y : H) :
    rankOneTC (c • x) (d • y) = (c * conj d) • rankOneTC x y := by
  apply Subtype.ext
  ext z
  simp only [rankOneTC, rankOne_apply, inner_smul_left, smul_smul,
    Submodule.coe_smul, smul_apply]
  congr 1
  ring
