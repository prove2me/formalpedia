-- Prove2me | solution 1 for GlobalTheory.ClopenPush.sec_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:45:36.667493+00:00
-- url     : https://prove2.me/submissions/a69ab482-ea0e-46d2-8cc9-16c8e44faed8

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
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
theorem _root_.solution {x : X} (hx : x ∉ range u) (z : X) : sec u s x z = 0 := by
  unfold sec
  rw [dif_neg hx]
end GlobalTheory.ClopenPush
