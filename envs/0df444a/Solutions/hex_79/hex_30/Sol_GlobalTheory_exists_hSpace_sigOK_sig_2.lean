-- Prove2me | solution 2 for GlobalTheory.exists_hSpace_sigOK_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:17.825152+00:00
-- url     : https://prove2.me/submissions/70d77438-df96-4592-9a3f-f38cedbe2a56

import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_13.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianSpaceSelfDualLatticeSignature
import Theorems.hex_98.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_bandSpace_sigOK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (D : D7) (P Q : ℕ), ∃ U : HSpace D.host.E, U.SigOK ∧ ∀ τ, U.sig τ = (P, Q) := by
  intro D P Q
  refine ⟨bandSpace D (P + Q) P (P + Q), bandSpace_sigOK D (P + Q) P (P + Q) le_rfl, fun τ => ?_⟩
  show (P + Q - (P + Q - P), P + Q - P) = (P, Q)
  congr 1 <;> omega
end GlobalTheory
