-- Prove2me | solution 1 for PositivityTheory.PfBern.Unit.hasTraceDistr_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:17:20.701446+00:00
-- url     : https://prove2.me/submissions/e80412ac-1595-4b6b-8f04-828e057efa1e

import Mathlib
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Definitions.hex_95.hex_8f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_LevelSmulSmul
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_HasTraceDistrOfAdmissible
import Theorems.hex_a8.hex_d6.Thm_PositivityTheory_PfBern_Unit_exists_testProj
import Theorems.hex_38.hex_64.Thm_PositivityTheory_PfBern_Unit_traceD_apply
import Theorems.hex_3f.hex_8c.Thm_PositivityTheory_PfBern_Unit_traceD_equiv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_d0.Thm_PositivityTheory_PfBern_Unit_trace_faithful


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose GroundTheory.Automorphic.Whittaker MeasureTheory
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.PfBern.Unit
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) [ρ.IsIrreducible] : HasTraceDistr ρ := by
  obtain ⟨Pr, hPr⟩ := exists_testProj (G := G)
  refine ⟨traceD μ hρ Pr, fun g S f hf => traceD_equiv μ hρ Pr hPr g S f hf, fun S hS => ?_⟩
  refine trace_faithful (μ := μ) hρ S fun f => ?_
  have := hS f f.2
  rwa [traceD_apply, hPr f] at this
end PositivityTheory.PfBern.Unit
