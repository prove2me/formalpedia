-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.mem_summandCuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:32:34.093761+00:00
-- url     : https://prove2.me/submissions/1b16a18e-baf2-4e9b-aae0-474364f8b7c4

import Mathlib
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand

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
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {V : Submodule ℂ (CuspL2 μ)} {φ : cuspForms K n} :
    φ ∈ summandCuspForms V ↔ φ ∈ centralCuspForms K n ∧ cuspVecL μ φ ∈ V :=
  Iff.rfl
end GroundTheory.Automorphic.CuspidalSpectrum
