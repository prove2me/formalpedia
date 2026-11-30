-- Prove2me | solution 1 for Formalism.MainNotions.J.zPr_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:28:15.646878+00:00
-- url     : https://prove2.me/submissions/38516e4b-9727-487f-8757-6b82cf654aaf

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_98.hex_c5.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_absNorm_ccK_pos
import Theorems.hex_57.hex_47.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_condE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) : 0 < zPr D := by
  unfold zPr
  have h1 : 0 < D.host.pde - 1 := by have := D.host.pde_prime.two_le; omega
  have h2 : 0 < D.host.pde' - 1 := by have := D.host.pde'_prime.two_le; omega
  have h3 := AbsolutelyIrreducibleSpan.absNorm_ccK_pos D
  have := AbsolutelyIrreducibleSpan.condE_pos D
  positivity
end Formalism.MainNotions.J
