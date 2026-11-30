-- Prove2me | solution 1 for GlobalTheory.CocyclePow.coeff_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:40.806524+00:00
-- url     : https://prove2.me/submissions/8a61bbe4-c671-4bbe-b27f-23719370557b

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C : Type} [Field C]
namespace GlobalTheory.CocyclePow
theorem _root_.solution {ρ κ β : Type} (j0 : κ → ρ) (j1 : β → ρ) (μ : β →₀ ℕ) (P : MvPowerSeries ρ C) (ν : κ →₀ ℕ) :
    coeff ν (row j0 j1 μ P) = coeff (ν.mapDomain j0 + μ.mapDomain j1) P := rfl
end GlobalTheory.CocyclePow
