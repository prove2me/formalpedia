-- Prove2me | solution 1 for GlobalTheory.Mem.Top.ColOwe.stdC_colsRe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:24:00.615152+00:00
-- url     : https://prove2.me/submissions/bbfaa880-9b4d-4c63-8018-7889b2910b0d

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRangeOfPowG
import Definitions.hex_ff.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColsReLev0
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_93.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
import Definitions.hex_d4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermEqExtraTied
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.ColOwe
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable (l : I.Laws) {Z : Later B (I.cols l)} (Z' : Later B (I.cols l))
set_option maxHeartbeats 8000000
namespace GlobalTheory.Mem.Top.ColOwe
theorem _root_.solution (T : ColsTiedSym (I.rec7 l Z)) (h : I.StdC l Z T) : I.StdC l Z' (colsRe Z' T) := fun u =>
  { h u with gl := { (h u).gl with } }
end GlobalTheory.Mem.Top.ColOwe
