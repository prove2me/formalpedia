-- Prove2me | solution 1 for ConditionalKappaBounds.G2.geometric_generic_of_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:55.029902+00:00
-- url     : https://prove2.me/submissions/f57d22ba-0f4e-4aa9-aa47-d92ebd93197c

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
import Definitions.hex_3e.hex_1e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GeoProdPow
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ConditionalKappaBounds ConditionalKappaBounds.G2
open Formalism.BasicNotions Formalism.MainNotions
namespace ConditionalKappaBounds.G2
theorem _root_.solution (hc : GaussianProductPowerBound) (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hU : UCard D) : ThetaNormsAndLinks.admG2 D := by
  obtain ⟨Y, hY8, -, -, hYg⟩ := P.g_Y
  have hf1 : 1 ≤ D.R.f := by
    unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega
  have hfk : D.R.f ≤ D.R.k := D.R.f_le_k
  have hb : 2 ≤ L.sc.b := by
    unfold Scale.b Scale.L
    have h1 : 1 < L.sc.x ^ L.sc.eps := Real.one_lt_rpow L.sc.one_lt_alt L.sc.eps_pos
    have h2 : Real.exp 1 < Real.exp (L.sc.x ^ L.sc.eps) := Real.exp_lt_exp.mpr h1
    have h3 := Real.exp_one_gt_d9
    linarith
  have h := hc D.R.f D.R.k D.R.r L.sc.b (D.host.g 0) (D.host.g 1) hf1 hfk hb
    (hY8.trans (hYg 0).1) (hY8.trans (hYg 1).1)
  unfold ThetaNormsAndLinks.admG2 ThetaNormsAndLinks.eSh LiftErrorLocal.delq
  rw [hU]
  exact h
end ConditionalKappaBounds.G2
