-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryRep.integrated_apply_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:39:01.657854+00:00
-- url     : https://prove2.me/submissions/e93ea64d-87f4-4274-9dc9-427571e8647c

import Mathlib
import Definitions.hex_5b.hex_4c.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_IsInvariantIffCommuteStarProjection
import Definitions.hex_9a.hex_ae.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_Integrated
import Theorems.hex_43.hex_db.Thm_GroundTheory_Automorphic_UnitaryRep_inner_integrated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryRep
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (π : UnitaryRep G H) (μ : Measure G)
namespace GroundTheory.Automorphic.UnitaryRep
theorem _root_.solution (f : G →₁[μ] ℂ) (v : H)
    (hint : Integrable (fun g => f g • π g v) μ) :
    π.integrated μ f v = ∫ g, f g • π g v ∂μ := by
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_integrated, ← integral_inner hint]
  simp_rw [inner_smul_right]
end GroundTheory.Automorphic.UnitaryRep
