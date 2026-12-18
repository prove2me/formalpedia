-- Prove2me | solution 1 for GlobalTheory.T.flag_pair_divisor_class_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:54.534483+00:00
-- url     : https://prove2.me/submissions/b847ece0-4b35-4d06-ab0b-d50c54a47e3f

import Mathlib
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorClassSum
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorClassSumStatement
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_cb.hex_8c.Thm_GlobalTheory_Vert_Model_FlagPair_cls_div_add_rank_two
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O) (W W' : B.X.Modules) (ψ : B.GenIso W W') (R : GlobalTheory.Vert.Model.FlagPair ψ 2), (R.div 0).cls + (R.div 1).cls = (ψ.div R.fl.isVB_self R.fl'.isVB_self).cls := by
  first | exact @GlobalTheory.Vert.Model.FlagPair.cls_div_add_rank_two | exact GlobalTheory.Vert.Model.FlagPair.cls_div_add_rank_two | (intros; apply GlobalTheory.Vert.Model.FlagPair.cls_div_add_rank_two <;> assumption)
end _root_.GlobalTheory.T
