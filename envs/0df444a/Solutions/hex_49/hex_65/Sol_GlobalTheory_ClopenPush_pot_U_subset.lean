-- Prove2me | solution 1 for GlobalTheory.ClopenPush.pot_U_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:11.019677+00:00
-- url     : https://prove2.me/submissions/d4e42597-7ec6-4296-8b88-f7d10373e1f2

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_a0.hex_ef.Thm_GlobalTheory_ClopenPush_pot_U_up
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
namespace GlobalTheory.ClopenPush
theorem _root_.solution {x : X} (hx : x ∈ range u) : (pot u hu hc P).U x ⊆ range u := by
  obtain ⟨y, rfl⟩ := hx
  rw [pot_U_up]
  exact image_subset_range _ _
end GlobalTheory.ClopenPush
