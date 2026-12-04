-- Prove2me | solution 1 for GlobalTheory.TypePlacesExhaust.eq_plGw_or_isConjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:18.82234+00:00
-- url     : https://prove2.me/submissions/7e884a1f-9b24-43f2-b7e5-0906ac1c4fa2

import Mathlib
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_5e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqPlGwOrIsConjPl
import Theorems.hex_5e.hex_c3.Thm_GlobalTheory_TypePlacesExhaust_isConjPl_conjPl
import Theorems.hex_9d.hex_99.Thm_GlobalTheory_TypePlacesExhaust_conjPl_injective
import Theorems.hex_48.hex_62.Thm_GlobalTheory_TypePlacesExhaust_conjPl_mem_placesOver
import Theorems.hex_fc.hex_90.Thm_GlobalTheory_TypePlacesExhaust_finrank_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TypePlacesExhaust
variable {R : Ranks} (H : Host R)
variable {H}
namespace GlobalTheory.TypePlacesExhaust
theorem _root_.solution : ∀ (D : D7) (k : Fin 2), ∀ w ∈ placesOver D.host.E (D.host.g k),
    ∃ v : D.nd.PlG k, w = D.naut.plGw k v ∨ IsConjPl D.host (D.naut.plGw k v) w := by
  intro D k w hw
  classical
  set S := placesOver D.host.E (D.host.g k) with hSdef
  set A : Set (HeightOneSpectrum (𝓞 D.host.E)) := D.naut.plGw k '' Set.univ with hAdef
  set B : Set (HeightOneSpectrum (𝓞 D.host.E)) := conjPl D.host '' A with hBdef
  have hAS : A ⊆ S := by
    rintro _ ⟨v, -, rfl⟩
    exact D.naut.plGw_over k v
  have hBS : B ⊆ S := by
    rintro _ ⟨u, hu, rfl⟩
    exact conjPl_mem_placesOver (hAS hu)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨_, ⟨v', -, rfl⟩, h⟩
    exact D.naut.plGw_nconj k v' v (h ▸ isConjPl_conjPl _)
  have hS : S.ncard = 2 * D.R.f := by rw [hSdef, D.nd.g_split k, finrank_E]
  have hSfin : S.Finite := Set.finite_of_ncard_pos (by rw [hS]; unfold Ranks.f Ranks.n; positivity)
  have hA : A.ncard = D.R.f := by
    rw [hAdef, Set.ncard_image_of_injective _ (D.naut.plGw_inj k), Set.ncard_univ, Nat.card_eq_fintype_card,
      D.nd.card_PlG k]
  have hB : B.ncard = D.R.f := by
    rw [hBdef, Set.ncard_image_of_injective _ conjPl_injective, hA]
  have hAfin : A.Finite := hSfin.subset hAS
  have hBfin : B.Finite := hSfin.subset hBS
  have hU : A ∪ B = S := Set.eq_of_subset_of_ncard_le (Set.union_subset hAS hBS)
    (by rw [Set.ncard_union_eq hdisj hAfin hBfin, hA, hB, hS]; ring_nf; rfl) hSfin
  rw [← hU] at hw
  rcases hw with ⟨v, -, rfl⟩ | ⟨_, ⟨v, -, rfl⟩, rfl⟩
  · exact ⟨v, Or.inl rfl⟩
  · exact ⟨v, Or.inr (isConjPl_conjPl _)⟩
end GlobalTheory.TypePlacesExhaust
