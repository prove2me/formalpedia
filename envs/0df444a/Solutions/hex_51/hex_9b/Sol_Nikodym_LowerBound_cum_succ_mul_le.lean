-- Prove2me | solution 1 for Nikodym.LowerBound.cum_succ_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:54:46.958839+00:00
-- url     : https://prove2.me/submissions/83266beb-33d6-4fd4-8a53-8ecf9167dc03

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Theorems.hex_fa.hex_a2.Thm_Nikodym_LowerBound_lift_downClosed
import Theorems.hex_cf.hex_df.Thm_Nikodym_LowerBound_layerCard_lift_eq_cum
import Theorems.hex_91.hex_0d.Thm_Nikodym_LowerBound_weighted_shadow


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) (t : ℕ) :
    (t + 1) * cum S (t + 1) ≤ (t + d + 1) * cum S t := by
  have := weighted_shadow (lift S) (lift_downClosed S hS) t
  rwa [layerCard_lift_eq_cum, layerCard_lift_eq_cum, ← Nat.add_assoc] at this
end Nikodym.LowerBound
