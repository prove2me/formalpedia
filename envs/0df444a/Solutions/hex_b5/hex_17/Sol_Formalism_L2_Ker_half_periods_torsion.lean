-- Prove2me | solution 1 for Formalism.L2.Ker.half_periods_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:30.587238+00:00
-- url     : https://prove2.me/submissions/32e47cb8-06dc-4556-a6eb-20633194ec67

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
import Theorems.hex_94.hex_2c.Thm_Formalism_L2_Ker_tw_nsmul_mem
import Theorems.hex_c0.hex_25.Thm_Formalism_L2_Ker_nsmul_mem_tw
import Theorems.hex_75.hex_41.Thm_Formalism_L2_Ker_negExpS_cases
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution : HalvesTor := by
  intro E _ _ _ ι _ a b emb δ AA0 SS N N' c hc
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨s, hs, rfl⟩
    exact ⟨c • s, tw_nsmul_mem _ c hc _ (negExpS_cases SS) hs, map_nsmul _ _ _⟩
  · rintro x ⟨s, hs, rfl⟩
    exact ⟨c • s, tw_nsmul_mem _ c hc _ (expS_cases SS) hs, map_nsmul _ _ _⟩
  · rintro x ⟨s, hs, rfl⟩
    exact ⟨c • s, nsmul_mem_tw _ c hc _ (expS_cases SS) hs, map_nsmul _ _ _⟩
end Formalism.L2.Ker
