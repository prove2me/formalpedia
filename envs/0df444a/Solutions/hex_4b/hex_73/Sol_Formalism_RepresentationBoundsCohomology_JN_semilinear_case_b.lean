-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.semilinear_case_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:22.932826+00:00
-- url     : https://prove2.me/submissions/bd5b94d6-fcdd-4c4e-9d1d-accf47330d8a

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Theorems.hex_1e.hex_1a.Thm_Formalism_RepresentationBoundsCohomology_N1_base_wach_holds
import Theorems.hex_b2.hex_08.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_two_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatSemiB := by
  intro ℓ _ A _ _ S ι pr D _ _ _ _ W M₀ V R P ρ κ _ _ _ _ _ _ _ L u jumps hRad hV hH hT hj y hy
  obtain ⟨hN, hφ, hγ⟩ := hV
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hH
  have hGQ := (base_wach_holds ℤ_[ℓ] A S).2.2 hRad
  have hmem : ∀ x, x ∈ V.N ↔ ∀ i, x i ∈ W.N i := by
    intro x; rw [hN]; simp [Submodule.mem_pi]
  let loc' : ρ → (ι → D) →ₗ[ℤ_[ℓ]] P := fun x => (L.loc x).comp (LinearMap.proj (L.lt x))
  refine consequence_two_top ℤ_[ℓ] A R S.base M₀ (ι → D) P V u M₀ (eigSet jumps M₀) ρ κ L.t L.γR L.locA
    loc' L.γl L.n L.a hGQ h1 h2 h3 h4 ?_ ?_ h7 ?_ h9 ?_ ?_ y hy
  · rintro x b d ⟨k, hk⟩
    exact h5 x b (d (L.lt x)) ⟨k, (hmem _).1 hk _⟩
  · rintro x d ⟨k, hk⟩
    show L.loc x (V.γ d (L.lt x)) = _
    rw [hγ]
    exact h6 x (d (L.lt x)) ⟨k, (hmem _).1 hk _⟩
  · intro x d hd
    exact h8 x _ ((hmem d).1 hd _)
  · rintro d ⟨k, hk⟩ hall
    refine (hmem d).2 fun i => hT i (d i) ⟨k, (hmem _).1 hk i⟩ ?_
    rintro x rfl
    exact hall x
  · intro x k j hj'
    exact Finset.mem_image.2 ⟨(L.a x k, j), Finset.mem_product.2 ⟨hj x k, hj'⟩, rfl⟩
end Formalism.RepresentationBoundsCohomology.JN
