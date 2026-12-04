-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.InductionInStages.eq_absC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:34:18.17099+00:00
-- url     : https://prove2.me/submissions/b5784f4c-1fb3-46ff-aba2-b1d7aaf412d9

import Definitions.hex_a4.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesA
import Definitions.hex_3c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_ProjectionSandwichLength
import Definitions.hex_20.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesB
import Theorems.hex_41.hex_73.Thm_PositivityTheory_Rg_Rs_InductionInStages_isAbsPow_absC
import Theorems.hex_0e.hex_e5.Thm_PositivityTheory_RSHS_ProjectionSandwichLength_eq_of_isAbsPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InductionInStages
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.InductionInStages
theorem _root_.solution {ν : HChar E} {x : ℝ} (h : ν.IsAbsPow x) : ν = Model.absC E (x : ℂ) :=
  PositivityTheory.RSHS.ProjectionSandwichLength.eq_of_isAbsPow h (isAbsPow_absC x)
end PositivityTheory.Rg.Rs.InductionInStages
