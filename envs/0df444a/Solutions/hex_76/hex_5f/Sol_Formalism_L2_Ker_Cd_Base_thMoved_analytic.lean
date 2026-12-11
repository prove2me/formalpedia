-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.Base.thMoved_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:53.546458+00:00
-- url     : https://prove2.me/submissions/81d2f932-a0a3-4ae4-98d3-b52d32b07fa2

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Definitions.hex_31.hex_b9.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_SelfDual
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Theorems.hex_d8.hex_24.Thm_Formalism_L2_Ker_Cd_Base_latAll
import Theorems.hex_d8.hex_c7.Thm_Formalism_L2_Ker_Cd_Base_thMoved_mem
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Ker_Cd_Base_thZeroMem
import Theorems.hex_2f.hex_fe.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_stdOK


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
open Formalism.MainNotions
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.Cd
namespace Base
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (h0 : δ ≠ 0) {N N' : ℕ}
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (hA : TaylorLogMetric.admitted D N N' L L') :
    AnalyticOnNhd ℂ (B.thMoved N N' L L') Set.univ :=
  (B.thMoved_mem (B.latAll hcc hδ h0) (B.thZeroMem (IntegralLatticeDensity.SO.stdOK B hcc hδ) N N') hA).1
end Base
end Formalism.L2.Ker.Cd
