-- Prove2me | solution 1 for Formalism.L2.Ker.kernel_comparison_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:13.330105+00:00
-- url     : https://prove2.me/submissions/8513ba4f-6e49-49ab-b332-189da197da86

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
namespace Formalism.L2.Ker
theorem _root_.solution : KerBridge := by
  intro D T e S N N' L L' Θ
  constructor
  · rintro ⟨n, r, t, hr, ht, h⟩
    exact ⟨n, r, t, fun k => (hr k).1, fun k p _ lam hp => (hr k).2 p lam hp,
      fun k => by obtain ⟨a, ha, h2⟩ := ht k; exact ⟨a, ha.1, ha.2, h2⟩, h⟩
  · rintro ⟨n, r, t, h1, h2, h3, h⟩
    exact ⟨n, r, t, fun k => ⟨h1 k, fun p _ lam hp => h2 k p lam hp⟩,
      fun k => by obtain ⟨a, ha, hb, hc⟩ := h3 k; exact ⟨a, ⟨ha, hb⟩, hc⟩, h⟩
end Formalism.L2.Ker
