-- Prove2me | solution 1 for LevelStatements.Lv.constantCoeff_piAlgHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:32:46.45207+00:00
-- url     : https://prove2.me/submissions/12625955-bee7-4b13-82bd-110f2a4ac440

import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_23.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_CycloSimple
import Definitions.hex_54.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_CycloDist
import Definitions.hex_f7.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PiSeries
import Definitions.hex_0b.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_MapEvalRingHomOfPiFamily
import Theorems.hex_1b.hex_df.Thm_LevelStatements_Lv_map_evalRingHom_piAlgHom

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
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution {O LL ι : Type} [CommRing O] [CommRing LL] [Algebra O LL]
    (ρ : ι → (PowerSeries O →ₐ[O] PowerSeries LL)) (i : ι) (a : PowerSeries O) :
    constantCoeff (piAlgHom ρ a) i = constantCoeff (ρ i a) := by
  rw [← map_evalRingHom_piAlgHom ρ i a, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  rfl
end LevelStatements.Lv
