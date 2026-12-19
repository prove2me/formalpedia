-- Prove2me | solution 1 for GlobalTheory.Mem.Top.ColOwe.colLay_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T07:25:42.689317+00:00
-- url     : https://prove2.me/submissions/89961626-bf99-4871-8cdd-0dc421397702

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRangeOfPowG
import Definitions.hex_ff.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColsReLev0
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_93.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
import Definitions.hex_d4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermEqExtraTied
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages
import Theorems.hex_3b.hex_71.Thm_GlobalTheory_Mem_Top_ColOwe_dGam_cols
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_LevelHecke_Main_herm
import Theorems.hex_02.hex_7a.Thm_GlobalTheory_Mem_Top_ColOwe_colLay_of_tied
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm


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
variable (h : I.Ok) (p : TC.Pins B X) (l : I.Laws)
variable (Z : Later B (I.cols l))
namespace GlobalTheory.Mem.Top.ColOwe
theorem _root_.solution (T : ColsTiedSym (I.rec7 l Z)) : ColLay (I.rec7 l Z) T.herm.base.lev0 (errOf T.herm) :=
  colLay_of_tied ⟨B, I.cols l, Z.W, Z.V, Z.S, Z.N, Z.G⟩ ⟨X⟩ (dGam_cols I l) T
end GlobalTheory.Mem.Top.ColOwe
