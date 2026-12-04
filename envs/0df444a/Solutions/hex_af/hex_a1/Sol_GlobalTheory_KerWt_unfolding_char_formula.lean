-- Prove2me | solution 1 for GlobalTheory.KerWt.unfolding_char_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:30.026718+00:00
-- url     : https://prove2.me/submissions/9e86901c-20bf-452f-a980-927285d52626

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_dc.hex_d6.Thm_GlobalTheory_KerWt_frInv_spec
import Theorems.hex_47.hex_db.Thm_Formalism_L2_Ker_jetMap_applyAt0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial
namespace GlobalTheory.KerWt
theorem _root_.solution : UnfCFormula := by
  intro D u C O i hi Θ Q y'
  have h : frInv O i (fun y => GL3Theta.evFr D Q (O.frm i y)) = Q := LinearMap.congr_fun (frInv_spec O hi) Q
  unfold unfC
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
  exact jetMap_applyAt0 D O.dgen Θ Q (O.frm (i + 1) y')
end GlobalTheory.KerWt
