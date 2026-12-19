-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archRepT_comm_starProjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:25:51.612388+00:00
-- url     : https://prove2.me/submissions/85a9bb5b-637f-49b2-9baa-f7d455a3d635

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_89.hex_01.Thm_GroundTheory_Automorphic_UnitaryRep_isInvariant_iff_commute_starProjection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {V : Submodule ℂ (CuspL2 μ)} [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (a : archGroup K n) :
    V.starProjection ∘L archRepT μ a = archRepT μ a ∘L V.starProjection := by
  have h := ((UnitaryRep.isInvariant_iff_commute_starProjection V).1 hV (archP K n a)).eq
  ext y
  have := congrArg (fun T : CuspL2 μ →L[ℂ] CuspL2 μ => T y) h
  exact this.symm
end GroundTheory.Automorphic.CuspidalSpectrum
