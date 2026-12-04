-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.aeval_apply_eq_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:37:01.896489+00:00
-- url     : https://prove2.me/submissions/ebae4451-6a80-4c4a-a6d6-54803993ea3f

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Theorems.hex_28.hex_53.Thm_GroundTheory_Automorphic_AutomorphicForm_map_aeval_apply_of_intertwine
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Submodule ℂ (cuspForms K n))
  (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
  (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V)
    (W : Submodule ℂ V) (hA : ∀ w ∈ W, A w ∈ W) (hAB : ∀ w ∈ W, A w = B w) (q : Polynomial ℂ)
    {w : V} (hw : w ∈ W) : Polynomial.aeval A q w = Polynomial.aeval B q w := by
  have h1 := AutomorphicForm.map_aeval_apply_of_intertwine W.subtype (A := A.restrict hA) (B := A)
    (fun _ => rfl) q ⟨w, hw⟩
  have h2 := AutomorphicForm.map_aeval_apply_of_intertwine W.subtype (A := A.restrict hA) (B := B)
    (fun x => hAB x x.2) q ⟨w, hw⟩
  exact h1.symm.trans h2
end GroundTheory.Automorphic.UnitaryAdmissible
