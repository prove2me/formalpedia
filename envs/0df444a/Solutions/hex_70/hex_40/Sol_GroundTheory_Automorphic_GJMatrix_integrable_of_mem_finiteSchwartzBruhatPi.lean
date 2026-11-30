-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.integrable_of_mem_finiteSchwartzBruhatPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:21:53.773172+00:00
-- url     : https://prove2.me/submissions/140d1772-4b34-47dc-aeb7-475aeafa0a33

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {f : (ι → 𝔸ᶠ[K]) → ℂ}
    (hf : f ∈ finiteSchwartzBruhatPi K) : Integrable f (finiteMeasurePi K) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2
end GroundTheory.Automorphic.GJMatrix
