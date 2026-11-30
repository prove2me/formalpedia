-- Prove2me | solution 1 for PositivityTheory.PfBern.Props1.isAdmissible_of_found
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:03:32.08138+00:00
-- url     : https://prove2.me/submissions/1e172fc2-34a0-4e3b-90da-578e83dc4fc0

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Theorems.hex_6b.hex_27.Thm_PositivityTheory_PfBern_Props1_fixed_eq_fixedVectors
import Theorems.hex_e7.hex_01.Thm_PositivityTheory_PfBern_Props1_isSmooth_found_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props1
open PositivityTheory.PfBern.Assembly
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.PfBern.Props1
theorem _root_.solution {ρ : Representation ℂ G V} (h : GroundTheory.Automorphic.IsAdmissible ρ) :
    GlobalTheory.PRep.IsAdmissible ρ := by
  refine ⟨(isSmooth_found_iff ρ).1 h.1, fun K hKo hKc => ?_⟩
  rw [fixed_eq_fixedVectors]
  exact h.2 K hKc hKo
end PositivityTheory.PfBern.Props1
