-- Prove2me | solution 1 for CompanionTheory.FamilyDerivativeExpansion.DecS.room
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T17:16:25.939541+00:00
-- url     : https://prove2.me/submissions/e90e0799-eb5d-4c4e-877d-674acdb9a699

import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Theorems.hex_6b.hex_9b.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_thr_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.FamilyDerivativeExpansion CompanionTheory.FamilyDerivativeExpansion.DecS
namespace CompanionTheory.FamilyDerivativeExpansion.DecS
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) {h : ℝ} (hh : 120 * (n : ℝ) ^ 3 ≤ h) :
    thrStar ε + (h / 8 + 1) < h := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := thr_le hn ε
  have := one_le_pow₀ (n := 3) hn'
  linarith
end CompanionTheory.FamilyDerivativeExpansion.DecS
