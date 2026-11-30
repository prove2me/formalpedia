-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.ker_quotsMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:32:24.858133+00:00
-- url     : https://prove2.me/submissions/fd2bd3a1-f878-46d5-9d51-f75701d19ede

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
import Theorems.hex_20.hex_41.Thm_Formalism_MainNotions_V_Pf_V2_Calc_secs_cons
import Theorems.hex_f8.hex_9c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_secs_nil
import Theorems.hex_e9.hex_45.Thm_Formalism_MainNotions_V_Pf_V2_Calc_range_lsmul_eq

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
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace GMod
theorem _root_.solution (ts : List (Deg k × R)) (F : GMod B R k) :
    LinearMap.ker (GMod.quotsMk ts F) = secs ts • (⊤ : Submodule R F.M) := by
  induction ts generalizing F with
  | nil =>
    rw [secs_nil, Submodule.bot_smul]
    exact LinearMap.ker_id
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    have h1 : LinearMap.ker (GMod.quotsMk ((d, s) :: ts) F) =
        (LinearMap.ker (GMod.quotsMk ts (F.quot s))).comap
          (LinearMap.range (LinearMap.lsmul R F.M s)).mkQ := LinearMap.ker_comp _ _
    rw [h1, ih (F.quot s), secs_cons, Submodule.sup_smul]
    have h2 : (secs ts • (⊤ : Submodule R (F.quot s).M)) =
        (secs ts • (⊤ : Submodule R F.M)).map (LinearMap.range (LinearMap.lsmul R F.M s)).mkQ := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rfl
    rw [h2, Submodule.comap_map_mkQ, range_lsmul_eq]
end GMod
end Formalism.MainNotions.V.Pf.V2.Calc
