-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.isIrreducible_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:12.883045+00:00
-- url     : https://prove2.me/submissions/f6391a37-8f41-4599-9b65-8c6828ae52fb

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.RestrictedTensor
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G₂ V}
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution (hρ : ρ.IsIrreducible) {f : G₁ →* G₂} (hf : Function.Surjective f) :
    Representation.IsIrreducible (ρ.comp f) := by
  let e : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun := fun X => ⟨X.toSubmodule, fun g x hx => by
        obtain ⟨h, rfl⟩ := hf g
        exact X.apply_mem_toSubmodule h hx⟩
      invFun := fun Y => ⟨Y.toSubmodule, fun h x hx => Y.apply_mem_toSubmodule (f h) hx⟩
      left_inv := fun X => rfl
      right_inv := fun Y => rfl
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.isSimpleOrder_iff e).2 hρ
end GroundTheory.Automorphic.RestrictedTensor
