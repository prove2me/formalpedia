-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.mem_span_words_of_valuation_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:51:47.735691+00:00
-- url     : https://prove2.me/submissions/e35c00b4-63a5-4590-b3ac-cac9493d48d9

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_b9.hex_dd.Thm_Formalism_MainNotions_LemmaBAlt_bounded_dominant_lower_set
import Theorems.hex_2b.hex_ae.Thm_Formalism_MainNotions_LemmaBAlt_support_subset_of_mem_span_image
import Theorems.hex_56.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_standard_word_set_eq_image
import Theorems.hex_09.hex_33.Thm_Formalism_MainNotions_LemmaBAlt_exists_linear_combination_words
import Theorems.hex_51.hex_58.Thm_Formalism_MainNotions_LemmaBAlt_lt_succ_set_eq_le_set

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hV : ValuationsAdditive D) (h17 : PathBasisOverRing D) (h18 : FirstLettersLowerSet D) [NeZero n]
    (F : Type) [Field F] (th M : Fin N → ℤ) {G : MvPolynomial (Fin N × Fin n) F} (hG : G ∈ Pol F n B)
    (hc : ∀ i : Fin N, ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} G ∧
      lam1S LL {j | j ≤ i} G ≤ ((M i : ℤ) : WithBot ℤ)) :
    G ∈ Submodule.span F (columnWord LL B F '' {x | ∀ i : Fin N, th i ≤ x.1.1.mu i.succ (lastIdx n) ∧
      x.1.1.mu i.succ 0 ≤ M i}) := by
  obtain ⟨l, rfl⟩ := exists_linear_combination_words LL B D h17 F hG
  have hli : LinearIndependent F (columnWord LL B F) := (h17 F N n LL B).1
  refine (Finsupp.mem_span_image_iff_linearCombination F).2 ⟨l, (Finsupp.mem_supported F _).2 ?_, rfl⟩
  intro x hx i
  have hVi := hV F (Fin N) LL n {j | j ≤ i}
  have h := (h18 F N n LL B i.succ (boundedDominantWeights (th i) (M i)) (bounded_dominant_lower_set _ _) _ hG).2 (by
    rw [lt_succ_set_eq_le_set]
    intro mu hmu hdom
    exact ⟨hdom, (hVi.2.2.2.2.1 _ _).1 (hc i).1 mu hmu, (hVi.2.2.2.2.2 _ _).1 (hc i).2 mu hmu⟩)
  rw [standard_word_set_eq_image LL B F (fun P => P.mu i.succ ∈ boundedDominantWeights (th i) (M i))] at h
  have := support_subset_of_mem_span_image hli l _ h hx
  exact this.2
end Formalism.MainNotions.LemmaBAlt
