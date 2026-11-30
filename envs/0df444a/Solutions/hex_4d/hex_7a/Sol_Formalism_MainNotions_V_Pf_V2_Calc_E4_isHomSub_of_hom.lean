-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.isHomSub_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:37.342684+00:00
-- url     : https://prove2.me/submissions/cfef4404-08c9-44d2-9bd1-15ff34d054f2

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution {𝔮 : Ideal R} (h : 𝔮.IsHomogeneous 𝒜) : (GMod.self 𝒜).IsHomSub 𝔮 := by
  classical
  have h2 : 𝔮 = Submodule.span R {x : R | x ∈ 𝔮 ∧ ∃ m, x ∈ 𝒜 m} := by
    apply le_antisymm
    · intro x hx
      rw [← DirectSum.sum_support_decompose 𝒜 x]
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨h i hx, i, SetLike.coe_mem _⟩
    · exact Submodule.span_le.mpr fun x hx => hx.1
  exact h2
end Formalism.MainNotions.V.Pf.V2.Calc.E4
