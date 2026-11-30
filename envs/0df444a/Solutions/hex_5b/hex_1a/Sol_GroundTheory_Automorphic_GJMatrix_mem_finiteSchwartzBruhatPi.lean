-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.mem_finiteSchwartzBruhatPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:30.322983+00:00
-- url     : https://prove2.me/submissions/912d4a31-de33-45ba-8962-2d6ed72e27d5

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
omit [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {f : (ι → 𝔸ᶠ[K]) → ℂ} :
    f ∈ finiteSchwartzBruhatPi K ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  Iff.rfl
end GroundTheory.Automorphic.GJMatrix
