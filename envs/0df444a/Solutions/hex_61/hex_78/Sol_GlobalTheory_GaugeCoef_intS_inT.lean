-- Prove2me | solution 1 for GlobalTheory.GaugeCoef.intS_inT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:53:39.109729+00:00
-- url     : https://prove2.me/submissions/8c653505-6366-411f-8bcd-68fba17dae31

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog
import Theorems.hex_d1.hex_2e.Thm_P2M_GlobalTheory_GaugeCoef_intS_X__3d36db704e83
import Theorems.hex_89.hex_c9.Thm_GlobalTheory_GaugeGermIntegral_intS_iff
import Theorems.hex_5a.hex_06.Thm_GlobalTheory_RowLaw_AddCurve_intS_iff
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_RowLaw_AddCurve_intS_subst
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst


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
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace GlobalTheory.GaugeCoef
theorem _root_.solution {V : VF C} {σ : Type} {f : PowerSeries C} (hf : ∀ n, V.Ge 0 (PowerSeries.coeff n f)) :
    IntS V (inT σ f) :=
  intS_subst (fun _ => constantCoeff_X _) (fun _ => intS_X' _) (intS_iff.2 hf)
end GlobalTheory.GaugeCoef
