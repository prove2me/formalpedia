-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.finite_of_isCompact_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:45:16.032894+00:00
-- url     : https://prove2.me/submissions/b3be7a4c-b936-4df7-9f08-980ab872fa8e

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Theorems.hex_79.hex_cf.Thm_GroundTheory_Automorphic_Anisotropic_finite_algebraMap_preimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution {α Y J : Type*} [Finite J] [TopologicalSpace Y] {X : Set Y}
    (hX : IsCompact X) (ψ : α → Y) (π : J → Y → 𝔸[K]) (hπ : ∀ j, Continuous (π j))
    (φ : α → J → K) (hφ : Function.Injective φ)
    (hψ : ∀ a j, π j (ψ a) = algebraMap K 𝔸[K] (φ a j)) : {a | ψ a ∈ X}.Finite := by
  have h : (Set.univ.pi fun j => algebraMap K 𝔸[K] ⁻¹' (π j '' X)).Finite :=
    Set.Finite.pi fun j => finite_algebraMap_preimage (hX.image (hπ j))
  refine Set.Finite.of_finite_image (h.subset ?_) hφ.injOn
  rintro _ ⟨a, ha, rfl⟩ j -
  exact ⟨ψ a, ha, hψ a j⟩
end GroundTheory.Automorphic.Anisotropic
