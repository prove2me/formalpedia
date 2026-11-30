-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Eqv_of_FQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:13.842251+00:00
-- url     : https://prove2.me/submissions/acc97e0c-a386-47f0-8b72-48ba2bcf6cbb

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Theorems.hex_62.hex_9c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_Int_iff
import Theorems.hex_ea.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Eqv_smul
import Theorems.hex_cc.hex_15.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Eqv_add
import Theorems.hex_fd.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Eqv_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {j : ℕ} {F : X.Fm j} (h : F ∈ X.FQ j) : Eqv X j F := by
  unfold Sys.FQ at h
  induction h using Submodule.span_induction with
  | mem x hx => exact ((mem_Int_iff X j x).1 hx).2
  | zero => exact Eqv_zero X j
  | add x y _ _ hx hy => exact Eqv_add X hx hy
  | smul a x _ hx => exact Eqv_smul X a hx
end Formalism.MainNotions.FormalGroupSystem.Pf
