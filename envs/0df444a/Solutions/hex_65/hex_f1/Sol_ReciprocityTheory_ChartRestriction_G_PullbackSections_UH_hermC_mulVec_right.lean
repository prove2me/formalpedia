-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.hermC_mulVec_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:00.404331+00:00
-- url     : https://prove2.me/submissions/85259f88-6bb3-496f-b311-5e8948a9e490

import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
import Theorems.hex_43.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_mulVec__5495b71fa929
import Theorems.hex_97.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_hermC_symm__fa1475af9852

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
theorem _root_.solution (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (hG : ∀ a b, cc (G a b) = G b a)
    (x : Matrix (Fin r) (Fin r) ℂ) (u y : Fin r → ℂ) :
    hermC τ G u (x.mulVec y) = ∑ b, conj (y b) * hermC τ G u (col x b) := by
  rw [hermC_symm' τ G hG, hermC_mulVec', map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← hermC_symm' τ G hG]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
