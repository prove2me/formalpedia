-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.vaddInv_bot_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:17.351697+00:00
-- url     : https://prove2.me/submissions/2f2b12a8-a89e-4662-b340-47013bf7ce7e

import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableAdd Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (Δ : AddSubgroup Y)
    (hν : ∀ y ∈ Δ, MeasurePreserving (fun z => y + z) ν ν) :
    VAddInvariantMeasure ((⊥ : AddSubgroup X).prod Δ) (X × Y) (μ.prod ν) := by
  refine ⟨fun c u hu => ?_⟩
  obtain ⟨⟨a, d⟩, hc⟩ := c
  have ha : a = 0 := AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hc).1
  have hd : d ∈ Δ := (AddSubgroup.mem_prod.1 hc).2
  subst ha
  have hmp : MeasurePreserving (Prod.map id (fun z => d + z)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (hν d hd)
  have hfun : (fun x : X × Y => (⟨(0, d), hc⟩ : ((⊥ : AddSubgroup X).prod Δ)) +ᵥ x) =
      Prod.map id (fun z => d + z) := by
    funext x
    refine Prod.ext ?_ rfl
    show (0 : X) + x.1 = x.1
    exact zero_add _
  rw [hfun]
  exact hmp.measure_preimage hu.nullMeasurableSet
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
