-- Prove2me | solution 1 for GlobalTheory.PlaceTensorStep.wAt_wAt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:24.067627+00:00
-- url     : https://prove2.me/submissions/8b3d0084-aad7-4cc6-9290-705846902b78

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_6e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorFinitePlaceHeisenbergSumBaseVectorStatement
import Definitions.hex_e2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBaseStatement
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlaceStatement
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_94.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorUpdateFactorFromBaseVector
import Theorems.hex_10.hex_93.Thm_GlobalTheory_T_cmAdeleIdempotentOfPlace_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceTensorStep
namespace GlobalTheory.PlaceTensorStep
theorem _root_.solution {D : D7} {m n : ℕ} (p : Place D) (w : Mx D m n) : wAt p (wAt p w) = wAt p w := by
  have h1 : idem D p * idem D p = idem D p := (GlobalTheory.T.cmAdeleIdempotentOfPlace_properties D).1 p
  funext i j
  show idem D p * (idem D p * w i j) = idem D p * w i j
  rw [← mul_assoc, h1]
end GlobalTheory.PlaceTensorStep
