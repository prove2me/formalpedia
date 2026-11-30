-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.phiInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:13:48.202176+00:00
-- url     : https://prove2.me/submissions/d81b1aed-bbbf-4b4e-b1ee-6cd9f303dd41

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Definitions.hex_7c.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetUpdateRowOneLast
import Definitions.hex_30.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FiniteImageOfEventually
import Theorems.hex_48.hex_91.Thm_PositivityTheory_RgUd_AB_BoxIntegration_phi_eq_zero_of_notMem
import Theorems.hex_30.hex_d9.Thm_PositivityTheory_RgUd_AB_BoxIntegration_finite_range_phi
import Theorems.hex_09.hex_be.Thm_PositivityTheory_RgUd_AB_BoxIntegration_measurable_phi
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
open PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.BoxIntegration
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution : PhiInt k := by
  intro _ _ ν _ n Λ hP F hF
  haveI := GlobalTheory.SplitWeil.t2Space (k := k)
  haveI := GlobalTheory.SplitWeil.secondCountable (k := k)
  obtain ⟨M, hM⟩ := ((finite_range_phi hP hF).image norm).bddAbove
  have hM' : ∀ w, ‖phi Λ F w‖ ≤ M := fun w => hM ⟨_, ⟨w, rfl⟩, rfl⟩
  set Q := Prod.snd '' tsupport F with hQdef
  have hQ : IsCompact Q := hF.2.image continuous_snd
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hQfin : (Measure.pi fun _ : Fin (n + 1) => ν) Q < ⊤ := hQ.measure_lt_top
  refine Integrable.mono' (g := Q.indicator fun _ => M) ?_ (measurable_phi hP hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  · exact (integrableOn_const hQfin.ne).integrable_indicator hQm
  · by_cases hw : w ∈ Q
    · rw [Set.indicator_of_mem hw]
      exact hM' w
    · rw [Set.indicator_of_notMem hw, phi_eq_zero_of_notMem hw, norm_zero]
end PositivityTheory.RgUd.AB.Pf
