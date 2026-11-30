-- Prove2me | solution 1 for Formalism.MainNotions.placeRankTwoOne.GapsA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:48:00.110857+00:00
-- url     : https://prove2.me/submissions/dfafc4ad-5d82-46e3-b143-290e0dee1076

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : Loc D X)
namespace Formalism.MainNotions.placeRankTwoOne
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} (P : ParameterChoice' D large₂) : GapsA D large₂ := by
  cases P
  rename_i z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 z42 z43 z44 z45
  unfold GapsA NN
  refine ⟨?_, fun τ i h => (z19 τ i h).1⟩
  have h3 : (0:ℝ) ≤ (D.R.N D.R.m : ℝ) ^ 3 := by positivity
  have ht : (0:ℝ) ≤ (D.R.t : ℝ) := by positivity
  linarith [z15.2.2.2.2.1]
end Formalism.MainNotions.placeRankTwoOne
