-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.tZeroExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:07:34.044153+00:00
-- url     : https://prove2.me/submissions/f80db452-5027-4d80-b34a-c75e9b640d43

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
import Theorems.hex_2c.hex_ec.Thm_kernel_lattice_t0_exists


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
variable {D : Car}
namespace Formalism.L2.Ker.Cd
theorem _root_.solution (hP : PeriodExists D) (hd : DMod8 D) (hst : LatStable D) : TZeroExists D := by
  intro cc δ hcc hδ
  obtain ⟨L, hL⟩ := hP cc δ hcc hδ
  have hmem : ∀ w : ℂ, w ∈ L.lattice ↔ w ∈ TaylorLogMetric.lamOf D cc δ := fun w => by rw [← hL]; rfl
  obtain ⟨t, h1, h2, h3⟩ := kernel_lattice_t0_exists L D.host.d hd
    (fun w hw => (hmem _).mpr (hst cc δ w ((hmem w).mp hw)))
  exact ⟨t, (hmem _).mp h1, fun h => h2 ((hmem _).mpr h), fun h => h3 ((hmem _).mpr h)⟩
end Formalism.L2.Ker.Cd
