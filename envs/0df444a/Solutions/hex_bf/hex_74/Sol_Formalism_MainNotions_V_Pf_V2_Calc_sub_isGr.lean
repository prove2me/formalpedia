-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.sub_isGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:58.643675+00:00
-- url     : https://prove2.me/submissions/7f1791c5-1e81-481a-bb6c-fe372ebeaac7

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Theorems.hex_73.hex_ad.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isInternal_comap
import Theorems.hex_ee.hex_e0.Thm_Formalism_MainNotions_V_Pf_V2_Calc_comp_mem_of_isHomSub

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
theorem _root_.solution [IsNoetherianRing R] (hF : F.IsGr 𝒜) {N : Submodule R F.M} (hN : F.IsHomSub N) :
    (F.sub N).IsGr 𝒜 := by
  let := hF.internal.chooseDecomposition
  refine ⟨?_, ?_, ?_⟩
  · intro d m a x ha hx
    exact hF.smul_mem ha hx
  · exact isInternal_comap F.gr (N.subtype.restrictScalars B) N.injective_subtype
      (fun x m => ⟨⟨_, comp_mem_of_isHomSub 𝒜 F hF.smul_mem hN x.2 m⟩, rfl⟩)
  · have := hF.fin
    have : IsNoetherian R F.M := isNoetherian_of_isNoetherianRing_of_finite R F.M
    exact (inferInstance : Module.Finite R N)
end Formalism.MainNotions.V.Pf.V2.Calc
