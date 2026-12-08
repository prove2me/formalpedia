-- Prove2me | solution 1 for GlobalTheory.ThLaws.transv_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:10:45.557572+00:00
-- url     : https://prove2.me/submissions/16e1e673-4125-4edf-854b-f9eae7b96a8d

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLawsStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointIsUnfoldingBasePointSpecStatement
import Definitions.hex_4d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionHomMulEmbeddedAnisotropic
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_ca.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaIntegrandIsUnfoldingTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.ThLaws
variable {D : D7}
namespace GlobalTheory.ThLaws
theorem _root_.solution {S : HSp D} {y v w : GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.VA S} (hvv : GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S v v = 0) :
    GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.transv S w v y = y + GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S y v • w - GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S y w • v := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.transv
  rw [hvv, mul_zero, zero_mul, zero_smul, sub_zero]
end GlobalTheory.ThLaws
