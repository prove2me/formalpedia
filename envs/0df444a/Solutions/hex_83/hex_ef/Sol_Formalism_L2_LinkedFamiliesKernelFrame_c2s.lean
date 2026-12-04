-- Prove2me | solution 1 for Formalism.L2.LinkedFamiliesKernelFrame.c2s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:06:34.772342+00:00
-- url     : https://prove2.me/submissions/78d78cbd-5ace-4946-94b1-4a874b7d14d6

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2
namespace Formalism.L2
namespace LinkedFamiliesKernelFrame
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : LinkedFamiliesKernelFrame Fm) : LinkedFamiliesLevelClass Fm := by
  obtain ⟨x0, h⟩ := h
  exact ⟨x0, fun x hx hx0 i => let ⟨T⟩ := h x hx hx0 i; ⟨T.toTiedDataS⟩⟩
end LinkedFamiliesKernelFrame
end Formalism.L2
