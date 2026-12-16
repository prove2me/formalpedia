-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.TwModel.exists_isTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:51.565356+00:00
-- url     : https://prove2.me/submissions/c9318f2e-cdb3-468f-a84a-8beb87b5f206

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Theorems.hex_e3.hex_26.Thm_GlobalTheory_Mem_Col2_TC_TwModel_exists_deep
import Theorems.hex_a2.hex_40.Thm_GlobalTheory_Mem_Col2_TC_TwModel_Q_star_nonempty
import Theorems.hex_f6.hex_30.Thm_GlobalTheory_Mem_Col2_TC_canon_isTw
import Theorems.hex_0f.hex_6c.Thm_GlobalTheory_Mem_Col2_TC_canon_ok
import Theorems.hex_6d.hex_29.Thm_GlobalTheory_Mem_Col2_TrueColsTest_later
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_Mem_Col2_TrueColsTest_law0
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.Mem.Col2.TC.TwModel
theorem _root_.solution : ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws), I.Ok ∧ I.IsTw ∧ TC.Pins B X ∧ I.Law0 l ∧
    (I.Q I.muStar).Nonempty ∧ Nonempty (TC.Later B (I.cols l)) := by
  obtain ⟨B, X, I, hL, h, hP, hD, -⟩ := exists_deep
  have hk := canon_ok h hD
  exact ⟨B, X, I.canon, TrueColsTest.laws hk, hk, I.canon_isTw, hP, TrueColsTest.law0 hk _, Q_star_nonempty hk,
    TrueColsTest.later _ hL⟩
end GlobalTheory.Mem.Col2.TC.TwModel
