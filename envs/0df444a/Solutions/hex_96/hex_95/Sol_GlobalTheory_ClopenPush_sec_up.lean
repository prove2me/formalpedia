-- Prove2me | solution 1 for GlobalTheory.ClopenPush.sec_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:09:29.942688+00:00
-- url     : https://prove2.me/submissions/1412d2d4-e187-4921-ab46-1426fdd50f9a

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_0d.hex_7b.Thm_GlobalTheory_ClopenPush_choose_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Topology
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory GlobalTheory.ClopenPush
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : Y → X)
variable {u}
variable (hu : IsOpenEmbedding u) (hc : IsClosed (range u)) (P : LocPot Y) (s : Y → Y → ℂ)
omit [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.ClopenPush
theorem _root_.solution (hi : Function.Injective u) (y y' : Y) : sec u s (u y) (u y') = s y y' := by
  unfold sec
  rw [dif_pos (mem_range_self y), dif_pos (mem_range_self y'), choose_eq hi, choose_eq hi]
end GlobalTheory.ClopenPush
