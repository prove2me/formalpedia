-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.integrable_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:29.596137+00:00
-- url     : https://prove2.me/submissions/e18f7e03-eb12-4409-858d-494383ad03c2

import Definitions.hex_96.hex_36.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ContOnPIterAvgTerm
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9e.hex_f0.Thm_Formalism_IndefR_Tow_SobPf_Avg_ae_mem_of_compl
import Theorems.hex_6c.hex_89.Thm_Formalism_IndefR_Tow_SobPf_Avg_aesm_of_continuousOn
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Avg
variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup F]
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hKm : MeasurableSet K) (hμK : μ Kᶜ = 0) {f : X → F} (hf : ContinuousOn f K) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact (integrable_const C).mono' (aesm_of_continuousOn hKm hμK hf) ((ae_mem_of_compl hμK).mono fun k hk => hC k hk)
end Formalism.IndefR.Tow.SobPf.Avg
