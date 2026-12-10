-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.hostFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:49:18.454335+00:00
-- url     : https://prove2.me/submissions/fb605e8f-fc01-42a3-ae42-b6d698f2ce71

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_aa.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerPerPair
import Definitions.hex_d6.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KernelLatticeT0Exists
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerFourSq
import Definitions.hex_39.hex_87.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerExtC
import Definitions.hex_e1.hex_63.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSelfDual
import Definitions.hex_b5.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSplit
import Definitions.hex_57.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetOrd
import Definitions.hex_41.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetFin
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerTens
import Definitions.hex_fc.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerLocIso
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Theorems.hex_5e.hex_b1.Thm_Formalism_L2_Ker_Cd_kQuad
import Theorems.hex_61.hex_ab.Thm_Formalism_L2_Ker_Cd_conjOnK
import Theorems.hex_dd.hex_7f.Thm_Formalism_L2_Ker_Cd_trPos
import Theorems.hex_91.hex_cb.Thm_Formalism_L2_Ker_Cd_cardTau
import Theorems.hex_7a.hex_ee.Thm_Formalism_L2_Ker_Cd_embInj
import Theorems.hex_f1.hex_ee.Thm_Formalism_L2_Ker_Cd_embOnK
import Theorems.hex_f0.hex_6f.Thm_Formalism_L2_Ker_Cd_phiNonReal
import Theorems.hex_fe.hex_4d.Thm_Formalism_L2_Ker_Cd_dMod8
import Theorems.hex_b5.hex_a4.Thm_Formalism_L2_Ker_Cd_sqrtInK
import Theorems.hex_a4.hex_3f.Thm_Formalism_L2_Ker_Cd_latStable
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_Ker_Cd_conjIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open NumberField Formalism.BasicNotions Classical IntermediateField
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable (D : Car)
namespace Formalism.L2.Ker.Cd
theorem _root_.solution : HostFacts D :=
  ⟨kQuad D, conjOnK D, trPos D, cardTau D, embInj D, embOnK D, phiNonReal D, dMod8 D, sqrtInK D, latStable D, conjIdeal D⟩
end Formalism.L2.Ker.Cd
