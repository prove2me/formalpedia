-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB.isAlgebraic_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:48:29.211301+00:00
-- url     : https://prove2.me/submissions/c94b75b2-ee5b-4c5d-b2f6-bf15d65387fa

import Mathlib
import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB
open MvPolynomial
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB
theorem _root_.solution {ιB : Type} {y : ιB → Ω} (hy : AlgebraicIndependent K y) [Algebra K ℂ]
    (φK : Ω →ₐ[K] ℂ) {a : Ω} (ha : IsAlgebraic (Algebra.adjoin K (Set.range y)) a) :
    IsAlgebraic (Algebra.adjoin K (Set.range (φK ∘ y))) (φK a) := by
  have hY : AlgebraicIndependent K (φK ∘ y) := hy.map' φK.toRingHom.injective
  by_contra hc
  have h1 : AlgebraicIndependent K (fun o : Option ιB => o.elim (φK a) (φK ∘ y)) :=
    AlgebraicIndependent.option_iff.mpr ⟨hY, hc⟩
  have h2 : AlgebraicIndependent K (fun o : Option ιB => o.elim a y) := by
    refine AlgebraicIndependent.of_comp φK ?_
    convert h1 using 1
    funext o; cases o <;> rfl
  exact ((AlgebraicIndependent.option_iff.mp h2).2) ha
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB
