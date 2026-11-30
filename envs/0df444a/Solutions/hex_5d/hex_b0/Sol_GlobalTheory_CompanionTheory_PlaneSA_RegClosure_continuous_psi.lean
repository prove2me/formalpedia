-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.RegClosure.continuous_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:36.979962+00:00
-- url     : https://prove2.me/submissions/87564588-7b6b-4e21-9cdb-228256c61bf6

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
import Definitions.hex_d6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTrace
import Theorems.hex_07.hex_77.Thm_GlobalTheory_CompanionTheory_PlaneSA_continuous_inc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegClosure
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.RegClosure
theorem _root_.solution (w : Pl F) : Continuous (psi (d := d) (β := β) w) := by
  refine continuous_q_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · exact continuous_const.add ((continuous_inc w).comp (continuous_re.sub continuous_const))
  · exact (continuous_inc w).comp continuous_imI
  · exact (continuous_inc w).comp continuous_imJ
  · exact (continuous_inc w).comp continuous_imK
end GlobalTheory.CompanionTheory.PlaneSA.RegClosure
