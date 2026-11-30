-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.isPrime_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:21:25.268543+00:00
-- url     : https://prove2.me/submissions/ea3af128-e75b-41ed-a225-4b0d3ffb845d

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
import Theorems.hex_8d.hex_49.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isPrime_of_dec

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
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (𝒜 : Deg k → Submodule B R) [inst : GradedAlgebra 𝒜] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hne : I ≠ ⊤)
    (h : ∀ {x y : R}, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ I → x ∈ I ∨ y ∈ I) : I.IsPrime :=
  @isPrime_of_dec (Lex (Deg k)) B R _ _ _ _ _ _ (inferInstanceAs (DecidableEq (Deg k)))
    (fun m => 𝒜 (ofLex m)) inst I hI hne h
end Formalism.MainNotions.V.Pf.V2.Calc
