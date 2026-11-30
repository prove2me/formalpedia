-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.exists_gens_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:21:56.207008+00:00
-- url     : https://prove2.me/submissions/eeda6057-f149-496d-9ef1-48d6e2946502

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_5d.hex_f7.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_exists_gens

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace GMod.IsGr
theorem _root_.solution {F : GMod B R k} (hF : F.IsGr 𝒜) :
    ∃ (T : Finset F.M) (dg : F.M → Deg k), (∀ x ∈ T, x ∈ F.gr (dg x)) ∧
      Submodule.span R (T : Set F.M) = ⊤ := by
  classical
  obtain ⟨T, hT, hspan⟩ := hF.exists_gens
  refine ⟨T, fun x => if h : ∃ m, x ∈ F.gr m then h.choose else 0, fun x hx => ?_, hspan⟩
  beta_reduce
  rw [dif_pos (hT x hx)]
  exact (hT x hx).choose_spec
end GMod.IsGr
end Formalism.MainNotions.V.Pf.V2.Calc
