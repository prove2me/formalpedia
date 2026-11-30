-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.chi_sub_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:03.800531+00:00
-- url     : https://prove2.me/submissions/0fb0cb37-60f7-49b0-82ce-43064c16f7a4

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_76.hex_d2.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_chi_subsingleton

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (ts : List (Deg k × R)) (G : GMod B R k) (N : Submodule R G.M) (hN : N = ⊥)
    (m : Deg k) : chi ts (G.sub N) m = 0 := by
  subst hN
  exact chi_subsingleton ts _ (inferInstanceAs (Subsingleton (⊥ : Submodule R G.M))) m
end Formalism.MainNotions.V.Pf.V2.Calc.E1
