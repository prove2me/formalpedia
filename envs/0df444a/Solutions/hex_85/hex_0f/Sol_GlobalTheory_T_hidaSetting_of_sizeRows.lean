-- Prove2me | solution 1 for GlobalTheory.T.hidaSetting_of_sizeRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:56:38.608188+00:00
-- url     : https://prove2.me/submissions/3d103cec-f145-494f-93a5-c98887e91ef9

import Mathlib
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestHypothesesAtMemberAdelicData
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsUIff
import Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_13.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestHypothesesAtMemberAdelicDataStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_f4.Thm_GlobalTheory_PrimIn_rowTest_setting_dat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ev fun K => ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl) (z : Dat (w.st Z) w.I hX T Wt), K.Over B.toPre → GrpTrue Z.N f → z.R.toRealDat.ExAt → ∀ L : SizeData₂ (w.st Z).toD7, GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows L → GlobalTheory.RowClaim.HidaSetting L z.R.toRealDat z.F.lv2 := by
  first | exact @GlobalTheory.PrimIn.rowTest_setting_dat | exact GlobalTheory.PrimIn.rowTest_setting_dat | (intros; apply GlobalTheory.PrimIn.rowTest_setting_dat <;> assumption)
end _root_.GlobalTheory.T
