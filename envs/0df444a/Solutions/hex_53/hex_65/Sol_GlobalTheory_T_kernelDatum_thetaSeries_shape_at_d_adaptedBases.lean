-- Prove2me | solution 1 for GlobalTheory.T.kernelDatum_thetaSeries_shape_at_d_adaptedBases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:40.06017+00:00
-- url     : https://prove2.me/submissions/c02af61b-bb20-49d3-8135-7c9a2fc31370

import Mathlib
import Definitions.hex_da.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBases
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBasesStatement
import Theorems.hex_c7.hex_6c.Thm_Formalism_BasicNotions_nuRowOK
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_a8.hex_ab.Thm_GlobalTheory_Ggeo_KerShapeD_thetaKernelShapeAtD_ofKer_of_hyp_adapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThLoc.Inputs → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.Hyp → t.Adapted → ∀ ep be sg, OrbitPlaces.ThetaKernelShapeAtD (OrbitPlaces.ofKer (nuRowOK D) t.ent ep be sg) Y := by
  first | exact @GlobalTheory.Ggeo.KerShapeD.thetaKernelShapeAtD_ofKer_of_hyp_adapted | exact GlobalTheory.Ggeo.KerShapeD.thetaKernelShapeAtD_ofKer_of_hyp_adapted | (intros; apply GlobalTheory.Ggeo.KerShapeD.thetaKernelShapeAtD_ofKer_of_hyp_adapted <;> assumption)
end _root_.GlobalTheory.T
