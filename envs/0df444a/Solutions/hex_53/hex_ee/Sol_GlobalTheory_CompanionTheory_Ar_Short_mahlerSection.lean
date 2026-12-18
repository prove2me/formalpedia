-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.mahlerSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T05:08:41.029509+00:00
-- url     : https://prove2.me/submissions/5f418be1-984c-48b5-99ed-ed154886e0a4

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
import Theorems.hex_52.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Short_defectConstDim
import Theorems.hex_22.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AutoClose_MahlerSectionOfConst_01a10f350158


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.MahlerSection.Statement := by
  intro n e δ h Z f u hp hc hm ha
  exact GroundTheory.Heights₂.Heights.AutoClose.MahlerSectionOfConst e (defectConstDim e) n δ h Z f u ⟨hp, hc, hm⟩ ha
end GlobalTheory.CompanionTheory.Ar.Short
