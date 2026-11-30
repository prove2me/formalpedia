-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ruleDev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:53:44.357823+00:00
-- url     : https://prove2.me/submissions/dadc502b-ab1e-4e84-8ebd-f1ff113f3d31

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
import Theorems.hex_91.hex_78.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isNoetherianRing_of_std
import Theorems.hex_f8.hex_cb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_step
import Theorems.hex_61.hex_3d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_good_bot
import Theorems.hex_10.hex_cd.Thm_Formalism_MainNotions_V_Pf_V2_Calc_good_step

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
variable {k : ℕ}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleGr → RuleDev := by
  intro hGr k X F hF
  have : IsNoetherianRing X.R := isNoetherianRing_of_std X.𝒜 X.std
  have : Module.Finite X.R F.M := hF.fin
  have : IsNoetherian X.R F.M := isNoetherian_of_isNoetherianRing_of_finite X.R F.M
  obtain ⟨N, hN, hmax⟩ := (set_has_maximal_iff_noetherian (R := X.R) (M := F.M)).2 inferInstance
    {N | Good X F N} ⟨⊥, good_bot X F⟩
  have htop : N = ⊤ := by
    by_contra hne
    have hNhom : F.IsHomSub N := by
      obtain ⟨t, Ns, _, _, _, rfl, hhom, _⟩ := hN
      exact hhom t
    obtain ⟨N', 𝔮, d, hlt, hN', h1, h2, h3, h4⟩ := step hGr X F hF N hNhom hne
    exact hmax N' (good_step X F hN hlt.le hN' h1 h2 h3 h4) hlt
  rw [htop] at hN
  exact hN
end Formalism.MainNotions.V.Pf.V2.Calc
