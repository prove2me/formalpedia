-- Prove2me | solution 1 for PI.OrbBoundFW.kvalGe_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:33:07.681151+00:00
-- url     : https://prove2.me/submissions/69385bd6-0e82-45ba-bbb4-4459c0a24eaa

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_32.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_AdmissibleOfJetBounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 l : ℕ} [Fact l.Prime]
    {nu : Lt → YoungDiagram} {Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]} {B B' : ℝ}
    (hK : Formalism.MainNotions.product_zeroth_first_parts.KvalGe N0 N1 l nu Th B) (hB : B' ≤ B) : Formalism.MainNotions.product_zeroth_first_parts.KvalGe N0 N1 l nu Th B' := by
  unfold Formalism.MainNotions.product_zeroth_first_parts.KvalGe at hK ⊢
  intro I m
  refine (hK I m).trans ?_
  have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hB)
end PI.OrbBoundFW
