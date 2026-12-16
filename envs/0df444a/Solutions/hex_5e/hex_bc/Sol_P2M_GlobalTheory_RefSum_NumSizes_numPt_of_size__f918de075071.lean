-- Prove2me | solution 1 for P2M_GlobalTheory_RefSum_NumSizes_numPt_of_size__f918de075071
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:57:30.344511+00:00
-- url     : https://prove2.me/submissions/c8826bbf-9c55-451c-9c79-22208668b8fa

import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalPointOfSize
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftLambdaBound
import Definitions.hex_ed.hex_84.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NumPt
import Definitions.hex_f0.hex_07.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NumPtOfSize
import Theorems.hex_c1.hex_e3.Thm_GlobalTheory_RefSum_NumSizes_numPt_alt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.NumSizes
variable {D : D7} {L : SizeData₂ D}
variable {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
namespace GlobalTheory.RefSum.NumSizes
theorem _root_.solution : _root_.GlobalTheory.CovTop.SizeCondition → _root_.GlobalTheory.RefSum.NumPtAlt := fun _ => _root_.GlobalTheory.RefSum.NumSizes.numPt_alt
end GlobalTheory.RefSum.NumSizes
