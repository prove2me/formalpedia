-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.finite_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:17.686323+00:00
-- url     : https://prove2.me/submissions/b16e8b43-1e04-460a-b004-c13e3b301b52

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_33.hex_31.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_genPiece_eq
import Theorems.hex_c1.hex_51.Thm_Formalism_MainNotions_V_Pf_V2_Calc_genPiece_fg
import Theorems.hex_94.hex_98.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_exists_gens_deg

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
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (h𝒜 : ⨆ d, 𝒜 d = ⊤) {F : GMod B R k}
    (hF : F.IsGr 𝒜) (m : Deg k) : Module.Finite B (F.gr m) := by
  obtain ⟨T, dg, hdg, hspan⟩ := hF.exists_gens_deg
  rw [Module.Finite.iff_fg, ← hF.genPiece_eq h𝒜 hdg hspan m]
  exact genPiece_fg h F T dg m
end GMod.IsGr
end Formalism.MainNotions.V.Pf.V2.Calc
