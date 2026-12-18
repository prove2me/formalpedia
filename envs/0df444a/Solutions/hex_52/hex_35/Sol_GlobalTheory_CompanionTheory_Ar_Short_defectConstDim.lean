-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.defectConstDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T05:05:10.024454+00:00
-- url     : https://prove2.me/submissions/60644bda-b510-475c-a57b-c89e13eeefc9

import Mathlib
import Definitions.hex_de.hex_07.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsGroupHomog
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_fb.hex_80.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IntStable
import Definitions.hex_59.hex_33.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ValNeBot
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_eb.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_DefiniteFormStabilizerFiniteAwayFromP
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_11.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMinusConeIntegralIndepStatement
import Definitions.hex_24.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMeasureOfProductStatement
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
import Theorems.hex_36.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Short_mahlerDefect_eq_sum
import Theorems.hex_39.hex_15.Thm_GlobalTheory_T_mahler_minus_cone_integral_indep
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial
namespace GlobalTheory.CompanionTheory.Ar.Short
theorem _root_.solution (e : ℕ) : DefectConstDim e := by
  intro n δ h Z f u u' hd hu hu'
  obtain ⟨c, g, d, hg, hsum⟩ := mahlerDefect_eq_sum h hd
  have hW : ∀ W ∈ Z.support, (Z W : ℝ) * (mahler h e (specFirst (g W) u) - coneIntegral h W e (fsLog h u)) =
      (Z W : ℝ) * (mahler h e (specFirst (g W) u') - coneIntegral h W e (fsLog h u')) := fun W hW => by
    have := GlobalTheory.T.mahler_minus_cone_integral_indep n e (d W) h W (g W) u u' (hd.prime W hW) (hg W hW).1 (hg W hW).2 (hu W hW)
      (hu' W hW)
    rw [this]
  rw [hsum u hu, hsum u' hu', Finset.sum_congr rfl hW]
end GlobalTheory.CompanionTheory.Ar.Short
