-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.UpS.has4_of_has3_of_sExt_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T11:16:54.550254+00:00
-- url     : https://prove2.me/submissions/eefbc091-de61-4a83-a894-8b77aac0a1e4

import Definitions.hex_6c.hex_4c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ExistsSPackIntegrable
import Definitions.hex_09.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelThreeToFourStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_a3.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CoreAltAltBis
import Definitions.hex_c8.hex_8f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_StepOf
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_e8.hex_f6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LevelThreeToFour
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1f.hex_07.Thm_GlobalTheory_Mem_SRe_UpS_goodIdempotent_real_of_harishChandra_series
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_Mem_SRe_UpS_pin_has3_to_has4_of_sat_new
import Theorems.hex_87.hex_a5.Thm_GlobalTheory_Mem_SRe_UpS_realOf
import Theorems.hex_bf.hex_1f.Thm_GlobalTheory_Mem_SRe_UpS_satOfDiscreteSeries
import Theorems.hex_4a.hex_83.Thm_GlobalTheory_Mem_SRe_exists_sPack_integrable_alt
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_Mem_SRe_satOfDiscreteSeries
import Theorems.hex_d3.hex_2b.Thm_GlobalTheory_Mem_VolMass_volumes_eq_masses_of_unfold
import Theorems.hex_3d.hex_7c.Thm_GlobalTheory_T_IwasawaDecomposition
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_VolRatioFromSecondClause_volumeRatio
import Theorems.hex_8f.hex_c9.Thm_GlobalTheory_VolRatioFromSiegelWeil_volumeRatio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.UpS
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV
  Formalism.L2.SG.RowDict Formalism.L2.SG.ConcreteSettingExists Formalism.MainNotions Formalism.L2.Forms MeasureTheory NumberField IsDedekindDomain
  GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
namespace GlobalTheory.Mem.SRe.UpS
theorem _root_.solution : GlobalTheory.Dec.DSInfChar → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.DiscreteSeriesUpqUnique → Formalism.L2.SG.RowsDef.RowsFinDim → HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Vol.DiscreteSeriesExist → Vol.FormalDegreeFormula₂ → StandardLattice.SiegelMassRatioCM → ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (p : _root_.GlobalTheory.Mem.Top.Bl.Parameters hL), p.S = SExt.none → LevelThreeCondition p.s → StepW (pinAnd (Has3 p.s)) (Has4 p.s) :=
  fun h1 h2 h3 h4 h5 hW hD hF _ _ p hS hM =>
    _root_.GlobalTheory.Mem.SRe.UpS.pin_has3_to_has4_of_sat_new p hS hM (satOfDiscreteSeries h1 h2 h3 h4 h5) (realOf hD hF) (_root_.GlobalTheory.Mem.SRe.exists_sPack_integrable_alt hW h5)
      (GlobalTheory.Mem.VolMass.volumes_eq_masses_of_unfold (GlobalTheory.VolRatioFromSiegelWeil.volumeRatio hW)) goodIdempotent_real_of_harishChandra_series
end GlobalTheory.Mem.SRe.UpS
