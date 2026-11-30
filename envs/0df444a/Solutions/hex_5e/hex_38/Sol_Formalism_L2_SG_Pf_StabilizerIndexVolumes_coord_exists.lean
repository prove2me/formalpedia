-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.coord_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:03:57.179271+00:00
-- url     : https://prove2.me/submissions/5aa03eb5-46b4-4c4e-ac4b-9c2b893a8c97

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
  [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution [FiniteDimensional E V] {n : ℕ} {f : Fin n → V} (hf : LinearIndependent E f) :
    ∃ φ : Fin n → V →ₗ[E] E, ∀ c d, φ c (f d) = if d = c then 1 else 0 := by
  classical
  have : ∀ c : Fin n, ∃ G : V →ₗ[E] E, ∀ d, G (f d) = if d = c then 1 else 0 := by
    intro c
    obtain ⟨G, hG⟩ := LinearMap.exists_extend ((Finsupp.lapply c).comp hf.repr)
    refine ⟨G, fun d => ?_⟩
    have h1 : G (f d) = (G.comp (Submodule.span E (Set.range f)).subtype) ⟨f d, Submodule.subset_span ⟨d, rfl⟩⟩ := rfl
    rw [h1, hG]
    rw [LinearMap.comp_apply, hf.repr_eq_single d _ rfl, Finsupp.lapply_apply, Finsupp.single_apply]
  choose φ hφ using this
  exact ⟨φ, hφ⟩
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
