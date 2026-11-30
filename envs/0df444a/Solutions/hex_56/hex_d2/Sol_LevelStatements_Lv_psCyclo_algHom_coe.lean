-- Prove2me | solution 1 for LevelStatements.Lv.psCyclo_algHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:00:11.947921+00:00
-- url     : https://prove2.me/submissions/64f6936a-f2e5-43f3-b745-846466624d90

import Definitions.hex_95.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCycloStatement
import Definitions.hex_82.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PolynomialCoePowerSeriesEqAevalX
import Theorems.hex_2e.hex_1e.Thm_LevelStatements_Lv_polynomial_coe_powerSeries_eq_aeval_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
namespace LevelStatements.Lv
theorem _root_.solution {O : Type*} [CommRing O] (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (P : Polynomial O) : φ (P : PowerSeries O) = Polynomial.aeval (φ X) P := by
  rw [polynomial_coe_powerSeries_eq_aeval_X P]
  exact (Polynomial.aeval_algHom_apply φ X P).symm
end LevelStatements.Lv
