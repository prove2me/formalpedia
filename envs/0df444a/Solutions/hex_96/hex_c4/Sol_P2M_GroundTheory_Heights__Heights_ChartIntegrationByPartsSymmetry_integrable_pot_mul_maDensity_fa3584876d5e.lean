-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_integrable_pot_mul_maDensity_fa3584876d5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:48.959221+00:00
-- url     : https://prove2.me/submissions/10667fea-04fd-4a7f-807c-8d102784e68f

import Mathlib
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_de.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyCocycle
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Theorems.hex_3e.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_hermChartPot_of_le_98d5bb553b65
import Theorems.hex_d4.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_cons_hermChartPot_48972275ef2e
import Theorems.hex_d1.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_maDensity_cons_sub_2b9662c201fb
import Theorems.hex_3b.hex_41.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyCocycleAlt_integrable_pairing_57c51adfe194


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
theorem _root_.solution {A B C D : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℂ}
    {T : Fin n → Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℂ} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (hD : D.PosDef) (hT : ∀ i, (T i).PosDef) :
    Integrable (fun y : Fin (n + 1) → ℂ => (hermChartPot A y - hermChartPot B y) *
      maDensity (Fin.cons (fun y' => hermChartPot C y' - hermChartPot D y') fun i => hermChartPot (T i)) y) := by
  have hs : ∀ X : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℂ, X.PosDef →
      ∀ j, ((Fin.cons X T : Fin (n + 1) → Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℂ) j).PosDef := by
    intro X hX j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hX
    · simpa using hT i
  have h1 := ChartEnergyCocycleAlt.integrable_pairing hA hB (hs C hC)
  have h2 := ChartEnergyCocycleAlt.integrable_pairing hA hB (hs D hD)
  refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
  simp only [ChartEnergyCocycleAlt.dens, cons_hermChartPot]
  rw [maDensity_cons_sub (contDiff_hermChartPot_of_le 2 hC) (contDiff_hermChartPot_of_le 2 hD)]
  simp only [Pi.sub_apply]
  ring
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
