-- Prove2me | solution 1 for GlobalTheory.GaugeCoef.ge_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:23:15.670477+00:00
-- url     : https://prove2.me/submissions/baa7a4c0-e805-48cd-89fd-cbf61f17f488

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog
import Theorems.hex_50.hex_f9.Thm_GlobalTheory_EmbSep_v_intCast_eq_zero
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_PlaceProj_ge_of_unit_mul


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
open GlobalTheory GlobalTheory.GaugeCoef
open scoped BigOperators
open Classical MvPowerSeries Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLaw.AddCurve GlobalTheory.CurveJet GlobalTheory.PlaceProj
variable {C : Type} [Field C]
namespace GlobalTheory.GaugeCoef
theorem _root_.solution (V : VF C) {k : ℕ} (hk : k < V.l) {x : C} (hx : V.Ge 0 x) :
    V.Ge 0 (x / (k.factorial : C)) := by
  have h0 : V.v ((k.factorial : ℤ) : C) = 0 := by
    refine GlobalTheory.EmbSep.v_intCast_eq_zero V ?_
    rw [Int.natCast_dvd_natCast, V.l_prime.dvd_factorial]
    omega
  rw [Int.cast_natCast] at h0
  have hne : (k.factorial : C) ≠ 0 := by
    intro h
    rw [h, V.v.map_zero] at h0
    exact WithTop.top_ne_zero h0
  refine ge_of_unit_mul h0 ?_
  rwa [mul_div_cancel₀ _ hne]
end GlobalTheory.GaugeCoef
