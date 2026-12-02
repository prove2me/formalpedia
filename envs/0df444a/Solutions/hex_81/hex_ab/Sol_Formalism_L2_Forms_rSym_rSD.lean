-- Prove2me | solution 1 for Formalism.L2.Forms.rSym_rSD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:35:34.730546+00:00
-- url     : https://prove2.me/submissions/057a9a8f-2685-4229-8715-d6a4481d720d

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_60.hex_46.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwLv
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Forms
theorem _root_.solution (R : Ranks) : rSym R.k (rSD R) = R.r := by
  unfold rSym rSD Ranks.r
  obtain ⟨j, hj⟩ := R.m_even
  have := R.two_le_m
  omega
end Formalism.L2.Forms
