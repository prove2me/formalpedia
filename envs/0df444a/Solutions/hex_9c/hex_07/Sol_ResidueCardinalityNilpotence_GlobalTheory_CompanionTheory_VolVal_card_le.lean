-- Prove2me | solution 1 for ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:55:19.879096+00:00
-- url     : https://prove2.me/submissions/8996a13c-0e4a-4a32-a800-2568fbf048e5

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCosetOfIsTensor
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BandMono
import Definitions.hex_a3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherBis
import Definitions.hex_7d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherTer
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherMore
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d9.hex_cd.Thm_GlobalTheory_FunObj_AaCoef_rank_le_bigN
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueCardinalityNilpotence
open GlobalTheory.SumSize GlobalTheory.RowClaim
noncomputable section
open ResidueCardinalityNilpotence.GlobalTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SumSize GlobalTheory.FunObj.AaCoef
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
namespace ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
theorem _root_.solution (t : T) (P : Pl D.host.E) {j : ℕ} (hj : j < D.R.m) :
    topRank (locGrid G t P) j + (D.R.m - 1 - j) ≤ bigN D := by
  have h := topRank_add (G := bareGrid P) one_le_sLen j
  have hr := rank_le_bigN P hj
  have hm : (bareGrid P).m = D.R.m := rfl
  show topRank (bareGrid P) j + (D.R.m - 1 - j) ≤ bigN D
  omega
end ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
