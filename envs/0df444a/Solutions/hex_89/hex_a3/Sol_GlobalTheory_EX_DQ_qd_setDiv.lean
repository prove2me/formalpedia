-- Prove2me | solution 1 for GlobalTheory.EX.DQ.qd_setDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:02.632746+00:00
-- url     : https://prove2.me/submissions/c9792383-0510-4ec5-a3d9-32ebafaf17e8

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_85.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwGoodOneSetDiv
import Theorems.hex_12.hex_09.Thm_GlobalTheory_EX_DQ_twGoodOne_setDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.EX.DQ NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ
namespace GlobalTheory.EX.DQ
theorem _root_.solution : ∀ (D : D7) (O : Obj D) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ),
    QD D O → QD (setDiv D N h) (O.tr N h) := by
  rintro D O N h ⟨h1, ⟨hc, N0, S, hS⟩, h3⟩
  refine ⟨h1, ⟨hc, N0, S, fun w hw => ⟨(hS w hw).1, fun a ha => ?_⟩⟩, h3⟩
  exact twGoodOne_setDiv D O N h N0 S _ _ _ _ _ ((hS w hw).2 a ha)
end GlobalTheory.EX.DQ
