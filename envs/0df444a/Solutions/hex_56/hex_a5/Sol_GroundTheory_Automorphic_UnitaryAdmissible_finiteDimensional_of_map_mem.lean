-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:17.379791+00:00
-- url     : https://prove2.me/submissions/d6ee25d1-4a9a-4b52-a62e-2eb0eb707f38

import Mathlib
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open MeasureTheory Filter Topology NumberField AutomorphicForm CuspidalSpectrum Reduction RightCosetSpace
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {S : Submodule ℂ M} {E : Submodule ℂ N} [FiniteDimensional ℂ E] (f : M →ₗ[ℂ] N)
    (hf : ∀ x ∈ S, f x ∈ E) (hinj : ∀ x ∈ S, f x = 0 → x = 0) : FiniteDimensional ℂ S := by
  let g : S →ₗ[ℂ] E := (f.domRestrict S).codRestrict E fun x => hf x x.2
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun x hx => Subtype.ext (hinj x x.2 ?_)
    exact congrArg Subtype.val hx
  exact Module.Finite.of_injective g hg
end GroundTheory.Automorphic.UnitaryAdmissible
