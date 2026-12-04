-- Prove2me | solution 1 for GlobalTheory.IndexAssembly.three_le_scale_of_pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:57.699884+00:00
-- url     : https://prove2.me/submissions/9a0cce89-5b6a-457f-a356-3298e835278b

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Theorems.hex_a2.hex_44.Thm_Formalism_BasicNotions_Scale_ez_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.IndexAssembly
theorem _root_.solution (h : 11 ≤ L.sc.x ^ (L.sc.ez / 5)) : 3 ≤ L.sc.x := by
  have := Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le (show L.sc.ez / 5 ≤ 1 by linarith [L.sc.eps_lt, L.sc.ez_le])
  rw [Real.rpow_one] at this
  linarith
end GlobalTheory.IndexAssembly
