-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.factorization_bound_mono_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:11:28.490208+00:00
-- url     : https://prove2.me/submissions/6fab2047-8ab7-4437-880b-963bc6dadab2

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {O Kf V V' : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] [AddCommGroup V] [Module O V] [AddCommGroup V'] [Module O V'] (p : ℕ) (be : V → V' → Kf)
    {A B : Submodule O V} {A' B' : Submodule O V'} (h : A ≤ B) (h' : A' ≤ B') {n : ℕ} {D : ℝ}
    (hf : FactorsLE p be A A' n D) : FactorsLE p be B B' n D := by
  rcases hf with h0 | ⟨x, y, hx, hy, rest⟩
  · exact Or.inl h0
  · exact Or.inr ⟨x, y, fun i => h (hx i), fun i => h' (hy i), rest⟩
end Formalism.MainNotions.flipOneThree.Pf
