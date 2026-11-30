-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.sum_ite_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:36:21.219301+00:00
-- url     : https://prove2.me/submissions/ef56a5d0-abec-4806-8660-89e1946a0dca

import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {α : Type} (s : Finset α) (c : α → Prop) [DecidablePred c] (f : α → ℕ) (M n : ℕ)
    (hf : ∀ x ∈ s, c x → f x ≤ M) (hc : (s.filter c).card ≤ n) : ∑ x ∈ s, (if c x then f x else 0) ≤ n * M := by
  rw [← Finset.sum_filter]
  calc ∑ x ∈ s.filter c, f x ≤ ∑ _x ∈ s.filter c, M :=
        Finset.sum_le_sum (fun x hx => by
          rw [Finset.mem_filter] at hx
          exact hf x hx.1 hx.2)
    _ = (s.filter c).card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * M := Nat.mul_le_mul_right _ hc
end Formalism.MainNotions.Pf14
