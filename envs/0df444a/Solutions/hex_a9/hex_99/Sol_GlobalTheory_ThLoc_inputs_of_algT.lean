-- Prove2me | solution 1 for GlobalTheory.ThLoc.inputs_of_algT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:15.00539+00:00
-- url     : https://prove2.me/submissions/4f5abdd6-8425-4c5d-96de-9c255d217aef

import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_c2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JInvNormLeOne
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodOrdinaryModelAtTwoCmLatticeSevenModEight
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocJetsAll
import Definitions.hex_b2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntSExpMulTranslate
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceExtendsToIso
import Definitions.hex_90.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaCMCurveTheoremsOfAlgebraicTransla
import Theorems.hex_03.hex_b8.Thm_Formalism_ELL_jetsTwo
import Theorems.hex_b1.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_ShapeDiagramLemmas_shape
import Theorems.hex_26.hex_86.Thm_Formalism_L2_Th1_B_jetsThree
import Theorems.hex_c7.hex_63.Thm_Formalism_L2_Th1_D_TwoPlaceCoordinateLemmas_shape
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_ThLoc_LocJets_jetsOdd
import Theorems.hex_71.hex_62.Thm_GlobalTheory_ThLoc_LocJets_jetsTwo
import Theorems.hex_ef.hex_d4.Thm_GlobalTheory_ThLoc_LocJets_shape
import Theorems.hex_93.hex_e6.Thm_GlobalTheory_ThLoc_cm1
import Theorems.hex_a0.hex_83.Thm_GlobalTheory_ThLoc_goodOrdinaryModelAtTwo_cmLattice_seven_mod_eight
import Theorems.hex_8d.hex_b4.Thm_GlobalTheory_ThLoc_locJets_all
import Theorems.hex_99.hex_b2.Thm_GlobalTheory_ThLoc_place_extends_to_iso
import Theorems.hex_b6.hex_1c.Thm_GlobalTheory_ThLoc_thetaZJetsThree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.ThLoc
namespace GlobalTheory.ThLoc
theorem _root_.solution (hT : Formalism.L2.KerInert.AlgTAll) : Inputs where
  jInt := cm1
  modelTwo := goodOrdinaryModelAtTwo_cmLattice_seven_mod_eight
  jetsOdd := locJets_all.1
  jetsTwo := locJets_all.2.1
  jetsThree := thetaZJetsThree
  shape := locJets_all.2.2
  algT := hT
  lamExt := place_extends_to_iso
end GlobalTheory.ThLoc
