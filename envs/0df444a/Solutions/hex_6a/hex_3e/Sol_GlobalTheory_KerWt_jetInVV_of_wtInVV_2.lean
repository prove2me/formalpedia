-- Prove2me | solution 2 for GlobalTheory.KerWt.jetInVV_of_wtInVV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:28:02.35905+00:00
-- url     : https://prove2.me/submissions/0313e1e7-2890-4eac-a190-1fcfeb61fa44

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_1e.hex_f0.Thm_GlobalTheory_KerWt_vv_in_weight
import Theorems.hex_1c.hex_35.Thm_GlobalTheory_KerWt_jet_in_vv_reduction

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
namespace GlobalTheory.KerWt
theorem _root_.solution (h2 : WtInVV) (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] (a b : ℕ) (hab : a ≤ b)
    (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (n : ι → ℕ)
    (hw : ∀ τ r, (lam' τ).natW r = extNu b (fun τ r => (lam τ).natW r + n τ) τ r) : JetInVV K lam lam' n :=
  jet_in_vv_reduction vv_in_weight h2 K ι a b hab lam lam' n hw
end GlobalTheory.KerWt
