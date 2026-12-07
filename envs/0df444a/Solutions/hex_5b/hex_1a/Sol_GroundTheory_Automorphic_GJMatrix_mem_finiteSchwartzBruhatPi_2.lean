-- Prove2me | solution 2 for GroundTheory.Automorphic.GJMatrix.mem_finiteSchwartzBruhatPi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:44.931489+00:00
-- url     : https://prove2.me/submissions/9d8f6947-1066-4ff6-86fe-dbcbaaf71be6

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
theorem solution {f : (ι → 𝔸ᶠ[K]) → ℂ} :
    f ∈ finiteSchwartzBruhatPi K ↔ IsLocallyConstant f ∧ HasCompactSupport f := by 
  exact Iff.rfl
