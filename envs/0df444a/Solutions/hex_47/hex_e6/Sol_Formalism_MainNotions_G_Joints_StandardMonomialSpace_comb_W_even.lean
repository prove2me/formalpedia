-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_W_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:00:49.622434+00:00
-- url     : https://prove2.me/submissions/b8c97147-d1d9-4144-b404-83ac92d87c29

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_fc.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_frame_top
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (x : ℤ) (hx : x ∈ F.letters j) (hW : F.IsW j x) :
    Even x := by
  classical
  have hx' := hx
  unfold Frames.letters at hx'
  rw [Finset.mem_filter, Finset.mem_Icc] at hx'
  obtain ⟨i, hi, rfl⟩ := comb_frame_top F hV (j - 1) x hx'.2 hx'.1.1 (r - 1)
    (Nat.sub_lt (NeZero.pos r) Nat.one_pos) hW
  exact (hV.2.2.2.2.1 (j - 1) i hi).2
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
