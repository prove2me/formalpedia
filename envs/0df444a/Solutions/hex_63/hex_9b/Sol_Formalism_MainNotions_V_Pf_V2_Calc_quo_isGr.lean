-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.quo_isGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:43.258384+00:00
-- url     : https://prove2.me/submissions/767211ec-8b54-4d00-a57f-99f49395408e

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Theorems.hex_92.hex_63.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isInternal_map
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
theorem _root_.solution (hF : F.IsGr 𝒜) {N : Submodule R F.M} (hN : F.IsHomSub N) :
    (F.quo N).IsGr 𝒜 := by
  let := hF.internal.chooseDecomposition
  refine ⟨?_, ?_, ?_⟩
  · rintro d m a _ ha ⟨x, hx, rfl⟩
    exact ⟨a • x, hF.smul_mem ha hx, rfl⟩
  · refine isInternal_map F.gr (N.mkQ.restrictScalars B) N.mkQ_surjective (fun x hx m => ?_)
    have hx' : x ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hx
    exact (Submodule.Quotient.mk_eq_zero N).2 (comp_mem_of_isHomSub 𝒜 F hF.smul_mem hN hx' m)
  · have := hF.fin
    exact (inferInstance : Module.Finite R (F.M ⧸ N))
end Formalism.MainNotions.V.Pf.V2.Calc
