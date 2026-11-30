-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.cont_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:37.931042+00:00
-- url     : https://prove2.me/submissions/06f71bcb-97ed-4bf0-8369-53699a1f639f

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {h : X × Y → ℂ} (hc : Continuous h) : Continuous fun x => ∫ y, h (x, y) ∂ν := by
  have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun x y => h (x, y)) hc isCompact_univ
  simpa only [Measure.restrict_univ] using this
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
