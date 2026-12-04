-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.map_mem_orthRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:06:28.546509+00:00
-- url     : https://prove2.me/submissions/abf0a541-7683-4b50-9de7-cef793d23170

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit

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
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {ι : M →ₗ[ℂ] H} {Vc U : Submodule ℂ M} {A A' : M → M}
    (hAV : ∀ x ∈ Vc, A x ∈ Vc)
    (hA : ∀ x ∈ U, ∀ y ∈ Vc, inner ℂ (ι (A' x)) (ι y) = inner ℂ (ι x) (ι (A y)))
    (hU : ∀ u ∈ U, A' u ∈ U) {v : M} (hv : v ∈ orthRel ι Vc U) : A v ∈ orthRel ι Vc U :=
  ⟨hAV v hv.1, fun u hu => by
    rw [← hA u hu v hv.1]
    exact hv.2 _ (hU u hu)⟩
end GroundTheory.Automorphic.AutomorphicForm
