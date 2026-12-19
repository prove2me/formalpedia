-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.topologicalClosure_map_summandCuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:21.084778+00:00
-- url     : https://prove2.me/submissions/e489ba0e-2734-4fa7-86c1-5b171eb25a17

import Mathlib
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}
variable {V : Submodule ℂ (CuspL2 μ)} (hVc : IsClosed (V : Set (CuspL2 μ)))
  (hV : (cuspRepT μ).IsInvariant V)
include hVc hV
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution [CompleteSpace V]
    (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) (hne : summandCuspForms V ≠ ⊥) :
    ((summandCuspForms V).map (cuspVecL μ)).topologicalClosure = V := by
  refine le_antisymm ?_ (le_topologicalClosure_map hV hirr le_rfl
    (summandCuspForms_stable_ρ hVc hV) (summandCuspForms_stable_σ hV) (summandCuspForms_stable_τ hV) hne)
  refine Submodule.topologicalClosure_minimal _ ?_ hVc
  rintro _ ⟨φ, hφ, rfl⟩
  exact hφ.2
end GroundTheory.Automorphic.CuspidalSpectrum
