-- Prove2me | solution 1 for P2M_GlobalTheory_ClopenPush_pot___of_not_622aa90296b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:32.529514+00:00
-- url     : https://prove2.me/submissions/49659f53-d2a0-4575-991a-d728d63e8454

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change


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
namespace GlobalTheory.ClopenPush
theorem _root_.solution {x : X} (hx : x ∉ range u) (z : X) : (pot u hu hc P).φ x z = 0 := by
  change (if h : x ∈ range u then (if hz : z ∈ range u then P.φ h.choose hz.choose else 0)
    else 0) = _
  rw [dif_neg hx]
end GlobalTheory.ClopenPush
