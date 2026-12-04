-- Prove2me | solution 1 for GlobalTheory.Fc.Built.ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:26:26.728287+00:00
-- url     : https://prove2.me/submissions/5d7b8fc0-ab76-45aa-b57b-233134b51a14

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
namespace GlobalTheory.Fc
namespace Built
theorem _root_.solution {κ : Par} {R : BdP Bd}
    (h : ∀ (K : Ctx) (β : BPt K) (c : ℝ) (b : Bd β.D β.O c), κ.Of K → β.Is Q → Lk K β c b → R β.D β.O c b)
    {D : D7} {O : Obj D} {c : ℝ} {b : Bd D O c} (hb : Built Q Lk κ D O c b) : R D O c b := by
  obtain ⟨K, β, b', h0, h1, h2, h3⟩ := hb
  cases h3
  exact h K β c _ h0 h1 h2
end Built
end GlobalTheory.Fc
