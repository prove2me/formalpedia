-- Prove2me | solution 1 for GlobalTheory.Diag.PG.labels_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:31:26.006868+00:00
-- url     : https://prove2.me/submissions/75a12f14-aee8-476e-9a69-bd3332e3406c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)
namespace GlobalTheory.Diag.PG
theorem _root_.solution (x eps CG : ℝ) : Labels D x eps CG ↔ DeadLabels D.host ∧ LiveLabels D x eps CG :=
  ⟨fun h => ⟨⟨h.secondLabelsNonempty, h.j0⟩, h.split, h.CG_pos, h.Gam⟩, fun h => ⟨h.1.secondLabelsNonempty, h.1.j0, h.2.split, h.2.CG_pos, h.2.Gam⟩⟩
end GlobalTheory.Diag.PG
