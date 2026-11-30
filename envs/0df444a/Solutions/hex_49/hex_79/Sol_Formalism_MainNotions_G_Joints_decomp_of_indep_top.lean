-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.decomp_of_indep_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:29:42.467285+00:00
-- url     : https://prove2.me/submissions/fad85e22-3fcc-4eac-b383-b607af814f10

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] (A : I → Submodule K V)
    (hi : iSupIndep A) (ht : (⨆ i, A i) = ⊤) : ∃ e : I → Module.End K V, DecSys A e := by
  classical
  have hint : DirectSum.IsInternal A := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  let φ : (DirectSum I fun i => A i) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hint
  have hφ : ∀ y, φ y = DirectSum.coeLinearMap A y := fun y => rfl
  let e : I → Module.End K V := fun i =>
    (A i).subtype ∘ₗ DirectSum.component K I (fun i => A i) i ∘ₗ φ.symm.toLinearMap
  have he : ∀ i x, e i x = ((φ.symm x) i : V) := fun i x => rfl
  have hlof : ∀ (i : I) (x : V) (hx : x ∈ A i), φ.symm x = DirectSum.lof K I (fun i => A i) i ⟨x, hx⟩ := by
    intro i x hx
    rw [LinearEquiv.symm_apply_eq, hφ, DirectSum.coeLinearMap_lof]
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro mu x hx
    rw [he, hlof mu x hx, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · intro mu nu hne x hx
    rw [he, hlof nu x hx, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
    rfl
  · intro x
    refine ⟨(φ.symm x).support, ?_⟩
    have h1 : x = φ (φ.symm x) := (φ.apply_symm_apply x).symm
    conv_lhs => rw [h1, hφ, DirectSum.coeLinearMap_eq_dfinsuppSum]
    rfl
  · intro mu x
    rw [he]
    exact ((φ.symm x) mu).2
end Formalism.MainNotions.G.Joints
