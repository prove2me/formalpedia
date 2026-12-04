-- Prove2me | solution 1 for GlobalTheory.VacuumFockLaws.cplxO_uMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:03:42.225331+00:00
-- url     : https://prove2.me/submissions/3d9c24d3-c7f1-4246-a814-e767cb250f55

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_VacuumFockLaws_onb_det
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_VacuumFockLaws_cart_mul_onb
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_7c.hex_55.Thm_GlobalTheory_FockVecInj_cplxO_unitMap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open GlobalTheory.Ker (ipO)
open scoped Classical ComplexConjugate
open GlobalTheory GlobalTheory.VacuumFockLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
namespace GlobalTheory.VacuumFockLaws
theorem _root_.solution (M : DSModel V S) (M' : DSModel W S') (l : FVar D W.rank V.rank) :
    cplxO (cart M l.1) (cart M' l.1) (uMap M M' l) = (I * uSgn M M' l) • uMap M M' l := by
  unfold uMap uSgn
  rw [GlobalTheory.FockVecInj.cplxO_unitMap (onb_det M l.1) (cart_mul_onb M l.1) (cart_mul_onb M' l.1)]
  congr 1
  push_cast
  ring
end GlobalTheory.VacuumFockLaws
