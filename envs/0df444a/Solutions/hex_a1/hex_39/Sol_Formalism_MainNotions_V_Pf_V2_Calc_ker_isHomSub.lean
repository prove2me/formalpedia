-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ker_isHomSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:19.24416+00:00
-- url     : https://prove2.me/submissions/dae8bb30-7547-4315-9b52-4be837504f53

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Theorems.hex_57.hex_4a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_comp_smul
import Theorems.hex_d6.hex_e6.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isHomSub_of_comp_mem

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
  (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜] {F : GMod B R k}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (hF : F.IsGr 𝒜) {d : Deg k} {s : R} (hs : s ∈ 𝒜 d) :
    F.IsHomSub (LinearMap.ker (LinearMap.lsmul R F.M s)) := by
  let := hF.internal.chooseDecomposition
  refine isHomSub_of_comp_mem F ?_
  intro x hx m
  have hx' : s • x = 0 := hx
  have := comp_smul 𝒜 F hF.smul_mem hs x m
  rw [hx'] at this
  show s • (decompose F.gr x m : F.M) = 0
  rw [← this]; simp
end Formalism.MainNotions.V.Pf.V2.Calc
